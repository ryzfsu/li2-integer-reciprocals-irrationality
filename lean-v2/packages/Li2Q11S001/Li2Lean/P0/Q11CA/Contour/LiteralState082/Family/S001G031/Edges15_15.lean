/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G031.Coordinates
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
def q11EdgeS001G031082E2U : Rat := ((79984098066843240409 : Rat) / 200602689021094205000)
def q11EdgeS001G031082E2LogArgument : Rat := ((7029568242670420675590050952375370487281 : Rat) / 40241438842493829491079455484582025000000)
def q11EdgeS001G031082E2AtanArgument : Rat := ((79984098066843240409 : Rat) / 25141843590000000000)
theorem q11EdgeS001G031082E2U_exact : q11EdgeS001G031082X - 2 = q11EdgeS001G031082E2U := by
  have hBridge1 : q11EdgeS001G031082X = N3.frac (481189476109031650409) (200602689021094205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481189476109031650409 : Int) * 1 - (2 : Int) * 200602689021094205000) * (200602689021094205000 : Int) = (79984098066843240409 : Int) * 200602689021094205000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082X - (2 : Rat)) = N3.frac (79984098066843240409) (200602689021094205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G031082E2U = N3.frac (79984098066843240409) (200602689021094205000) := rfl
  have hInt9 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79984098066843240409 : Int) * 200602689021094205000 = (79984098066843240409 : Int) * 200602689021094205000 := rfl
  have hBridge12 : (q11EdgeS001G031082X - (2 : Rat)) = q11EdgeS001G031082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G031082E2LogArgument_exact : q11EdgeS001G031082E2U ^ 2 + q11EdgeS001G031082Y ^ 2 = q11EdgeS001G031082E2LogArgument := by
  have hBridge1 : q11EdgeS001G031082E2U = N3.frac (79984098066843240409) (200602689021094205000) := rfl
  have hInt2 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79984098066843240409 : Int) * (79984098066843240409 : Int) * (40241438842493829491079455484582025000000 : Int) = (6397455943566396587490050952375370487281 : Int) * 200602689021094205000 * 200602689021094205000 := rfl
  have hBridge6 : (q11EdgeS001G031082E2U * q11EdgeS001G031082E2U) = N3.frac (6397455943566396587490050952375370487281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2U ^ 2) = (q11EdgeS001G031082E2U * q11EdgeS001G031082E2U) := pow_two q11EdgeS001G031082E2U
  have hBridge8 : (q11EdgeS001G031082E2U ^ 2) = N3.frac (6397455943566396587490050952375370487281) (40241438842493829491079455484582025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt10 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5028368718000000 : Int) * (5028368718000000 : Int) * (1609657553699753179643178219383281 : Int) = (25284491964160963524000000000000 : Int) * 40120537804218841 * 40120537804218841 := rfl
  have hBridge14 : (q11EdgeS001G031082Y * q11EdgeS001G031082Y) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G031082Y ^ 2) = (q11EdgeS001G031082Y * q11EdgeS001G031082Y) := pow_two q11EdgeS001G031082Y
  have hBridge16 : (q11EdgeS001G031082Y ^ 2) = N3.frac (25284491964160963524000000000000) (1609657553699753179643178219383281) := hBridge15.trans hBridge14
  have hInt17 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609657553699753179643178219383281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6397455943566396587490050952375370487281 : Int) * 1609657553699753179643178219383281 + (25284491964160963524000000000000 : Int) * 40241438842493829491079455484582025000000) * (40241438842493829491079455484582025000000 : Int) = (7029568242670420675590050952375370487281 : Int) * 40241438842493829491079455484582025000000 * 1609657553699753179643178219383281 := rfl
  have hBridge21 : ((q11EdgeS001G031082E2U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = N3.frac (7029568242670420675590050952375370487281) (40241438842493829491079455484582025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G031082E2LogArgument = N3.frac (7029568242670420675590050952375370487281) (40241438842493829491079455484582025000000) := rfl
  have hInt23 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7029568242670420675590050952375370487281 : Int) * 40241438842493829491079455484582025000000 = (7029568242670420675590050952375370487281 : Int) * 40241438842493829491079455484582025000000 := rfl
  have hBridge26 : ((q11EdgeS001G031082E2U ^ 2) + (q11EdgeS001G031082Y ^ 2)) = q11EdgeS001G031082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G031082E2AtanArgument_exact : q11EdgeS001G031082E2U / q11EdgeS001G031082Y = q11EdgeS001G031082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G031082E2U = N3.frac (79984098066843240409) (200602689021094205000) := rfl
  have hBridge2 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
  have hInt3 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5028368718000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79984098066843240409 : Int) * 40120537804218841 * (25141843590000000000 : Int) = (79984098066843240409 : Int) * 200602689021094205000 * (5028368718000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G031082E2U / q11EdgeS001G031082Y) = N3.frac (79984098066843240409) (25141843590000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G031082E2AtanArgument = N3.frac (79984098066843240409) (25141843590000000000) := rfl
  have hInt10 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79984098066843240409 : Int) * 25141843590000000000 = (79984098066843240409 : Int) * 25141843590000000000 := rfl
  have hBridge13 : (q11EdgeS001G031082E2U / q11EdgeS001G031082Y) = q11EdgeS001G031082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G031082E2LogK : Int := -2
def q11EdgeS001G031082E2LogDown : Rat := ((384135967469 : Rat) / 549755813888)
def q11EdgeS001G031082E2LogUp : Rat := ((768271934939 : Rat) / 1099511627776)
def q11EdgeS001G031082E2LogY : Rat := ((-165619846419 : Rat) / 933891781357)
theorem q11EdgeS001G031082E2LogK_exact : logRed q11EdgeS001G031082E2LogArgument = q11EdgeS001G031082E2LogK := by
  have hBridge1 : q11EdgeS001G031082E2LogArgument = N3.frac (7029568242670420675590050952375370487281) (40241438842493829491079455484582025000000) := rfl
  have hInt2 : (40241438842493829491079455484582025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9508409477703261758095132260366411719121 : Int) * 7029568242670420675590050952375370487281 + (-1660974737120684486861598099499291067387 : Int) * 40241438842493829491079455484582025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G031082E2LogArgument.num = (7029568242670420675590050952375370487281 : Int) ∧ q11EdgeS001G031082E2LogArgument.den = (40241438842493829491079455484582025000000 : Nat) := N3.canonical hInt2 (9508409477703261758095132260366411719121) (-1660974737120684486861598099499291067387) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7029568242670420675590050952375370487281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7029568242670420675590050952375370487281 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7029568242670420675590050952375370487281 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40241438842493829491079455484582025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40241438842493829491079455484582025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40241438842493829491079455484582025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7029568242670420675590050952375370487281 : Int) * 4 * (10060359710623457372769863871145506250000 : Int) = (7029568242670420675590050952375370487281 : Int) * 40241438842493829491079455484582025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G031082E2LogArgument / pow2z (-2 : Int)) = N3.frac (7029568242670420675590050952375370487281) (10060359710623457372769863871145506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (10060359710623457372769863871145506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10060359710623457372769863871145506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (7029568242670420675590050952375370487281 : Int) * 3 ≤ (4 : Int) * 10060359710623457372769863871145506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19152734114482567464309302627455913538157 rfl
  have hBridge43 : (q11EdgeS001G031082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (10060359710623457372769863871145506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10060359710623457372769863871145506249999 rfl
  have hInt46 : (2 : Int) * 10060359710623457372769863871145506250000 ≤ (7029568242670420675590050952375370487281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 967985306764347281230425114835098961843 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G031082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS001G031082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G031082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7029568242670420675590050952375370487281 : Int) - (Nat.log2 40241438842493829491079455484582025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS001G031082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS001G031082E2LogDown_exact : rdn (q11EdgeS001G031082E2LogArgument / pow2z q11EdgeS001G031082E2LogK) = q11EdgeS001G031082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G031082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G031082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G031082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G031082E2LogArgument = N3.frac (7029568242670420675590050952375370487281) (40241438842493829491079455484582025000000) := rfl
  have hInt11 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7029568242670420675590050952375370487281 : Int) * 4 * (10060359710623457372769863871145506250000 : Int) = (7029568242670420675590050952375370487281 : Int) * 40241438842493829491079455484582025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082E2LogArgument / pow2z q11EdgeS001G031082E2LogK) = N3.frac (7029568242670420675590050952375370487281) (10060359710623457372769863871145506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (10060359710623457372769863871145506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (768271934938 : Int) * 10060359710623457372769863871145506250000 ≤ (7029568242670420675590050952375370487281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8048667995437283057205465010330251817056 rfl
  have hInt19 : (7029568242670420675590050952375370487281 : Int) * 1099511627776 < ((768271934938 : Int)+1) * 10060359710623457372769863871145506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2011691715186174315564398860815254432943 rfl
  have hBridge20 : (rdn (q11EdgeS001G031082E2LogArgument / pow2z q11EdgeS001G031082E2LogK)) = N3.frac (768271934938) 1099511627776 := root129_rdn_cert (768271934938 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G031082E2LogDown = N3.frac (384135967469) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (768271934938 : Int) * 549755813888 = (384135967469 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G031082E2LogArgument / pow2z q11EdgeS001G031082E2LogK)) = q11EdgeS001G031082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G031082E2LogUp_exact : rup (q11EdgeS001G031082E2LogArgument / pow2z q11EdgeS001G031082E2LogK) = q11EdgeS001G031082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G031082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G031082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G031082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G031082E2LogArgument = N3.frac (7029568242670420675590050952375370487281) (40241438842493829491079455484582025000000) := rfl
  have hInt18 : (40241438842493829491079455484582025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10060359710623457372769863871145506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7029568242670420675590050952375370487281 : Int) * 4 * (10060359710623457372769863871145506250000 : Int) = (7029568242670420675590050952375370487281 : Int) * 40241438842493829491079455484582025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G031082E2LogArgument / pow2z q11EdgeS001G031082E2LogK) = N3.frac (7029568242670420675590050952375370487281) (10060359710623457372769863871145506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (10060359710623457372769863871145506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((768271934939 : Int)-1) * 10060359710623457372769863871145506250000 < (7029568242670420675590050952375370487281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8048667995437283057205465010330251817055 rfl
  have hInt26 : (7029568242670420675590050952375370487281 : Int) * 1099511627776 ≤ (768271934939 : Int) * 10060359710623457372769863871145506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2011691715186174315564398860815254432944 rfl
  have hBridge27 : (rup (q11EdgeS001G031082E2LogArgument / pow2z q11EdgeS001G031082E2LogK)) = N3.frac (768271934939) 1099511627776 := root129_rup_cert (768271934939 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G031082E2LogUp = N3.frac (768271934939) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (768271934939 : Int) * 1099511627776 = (768271934939 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G031082E2LogArgument / pow2z q11EdgeS001G031082E2LogK)) = q11EdgeS001G031082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G031082E2LogY_exact : logCoordinate q11EdgeS001G031082E2LogDown = q11EdgeS001G031082E2LogY := by
  have hBridge1 : q11EdgeS001G031082E2LogDown = N3.frac (384135967469) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((384135967469 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-165619846419 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G031082E2LogDown - (1 : Rat)) = N3.frac (-165619846419) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((384135967469 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (933891781357 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G031082E2LogDown + (1 : Rat)) = N3.frac (933891781357) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-165619846419 : Int) * 549755813888 * (933891781357 : Int) = (-165619846419 : Int) * 549755813888 * (933891781357 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G031082E2LogDown - (1 : Rat)) / (q11EdgeS001G031082E2LogDown + (1 : Rat))) = N3.frac (-165619846419) (933891781357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G031082E2LogDown = ((q11EdgeS001G031082E2LogDown - (1 : Rat)) / (q11EdgeS001G031082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G031082E2LogDown = N3.frac (-165619846419) (933891781357) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt23 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-165619846419 : Int) * 933891781357 = (-165619846419 : Int) * 933891781357 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G031082E2LogDown = q11EdgeS001G031082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G031082E2LogH0 : Rat := ((196355245406989508773664695879992942966855447738960765747331246391794862851841425142192520792677653443732528168135871394668 : Rat) / 194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865)
def q11EdgeS001G031082E2LogH1 : Rat := ((227058271512110726672578268605822749368842862530720485967559679622453584097059632984606111448888769 : Rat) / 668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155)
def q11EdgeS001G031082E2LogH2 : Rat := ((52258602174220216751078509676336751869962182021190912379429962728087249248 : Rat) / 255411266244632265525060574427982240687146206664137028682337847818311711865)
def q11EdgeS001G031082E2LogH3 : Rat := ((8577118308356562041043044887637938370149183486375 : Rat) / 58570231278614959209207782074905416946641984629277)
def q11EdgeS001G031082E2LogH4 : Rat := ((9840561853898335944487988 : Rat) / 86343232069328918583383451)
def q11EdgeS001G031082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082E2LogP1 : Rat := ((27429933527853147123561 : Rat) / 872153859286150692761449)
def q11EdgeS001G031082E2LogP2 : Rat := ((752401253342442197505786831073734408201320721 : Rat) / 760652354267726742976724442531239181125220579601)
def q11EdgeS001G031082E2LogP3 : Rat := ((20638316365456585010476333771905482736197500934093142347922376607481 : Rat) / 663405886349694196168988505007746079706873264062693580993085319008601849)
def q11EdgeS001G031082E2LogP4 : Rat := ((566107646031277886084121631534146524788709651436047344326777671931249294402666368703959841 : Rat) / 578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201)
def q11EdgeS001G031082E2LogP5 : Rat := ((15528295100247370887990008169114163205650978878168710768919854831941785162366897128376937250456025616899608913801 : Rat) / 504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249)
def q11EdgeS001G031082E2LogP6 : Rat := ((425940102400673105012663301331629876995624221770975403413174277882428662046251711292103321811458508071962990828436134801842158745165361 : Rat) / 440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801)
theorem q11EdgeS001G031082E2LogH6_exact : hsum (q11EdgeS001G031082E2LogY ^ 2) 6 0 = q11EdgeS001G031082E2LogH6 := by
  have hBridge1 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt2 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge6 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge8 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G031082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G031082E2LogH5_exact : hsum (q11EdgeS001G031082E2LogY ^ 2) 5 1 = q11EdgeS001G031082E2LogH5 := by
  have hBridge1 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt2 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge6 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge8 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27429933527853147123561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 872153859286150692761449 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH6)) = q11EdgeS001G031082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 5 0 q11EdgeS001G031082E2LogH6 q11EdgeS001G031082E2LogH5 q11EdgeS001G031082E2LogH6_exact hBridge32
theorem q11EdgeS001G031082E2LogH4_exact : hsum (q11EdgeS001G031082E2LogY ^ 2) 4 2 = q11EdgeS001G031082E2LogH4 := by
  have hBridge1 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt2 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge6 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge8 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E2LogH4 = N3.frac (9840561853898335944487988) (86343232069328918583383451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9593692452147657620375939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27429933527853147123561 : Int) * (1 : Int) * (9593692452147657620375939 : Int) = (27429933527853147123561 : Int) * 872153859286150692761449 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH5) = N3.frac (27429933527853147123561) (9593692452147657620375939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9593692452147657620375939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86343232069328918583383451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9593692452147657620375939 + (27429933527853147123561 : Int) * 9) * (86343232069328918583383451 : Int) = (9840561853898335944487988 : Int) * 9 * 9593692452147657620375939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH5)) = N3.frac (9840561853898335944487988) (86343232069328918583383451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86343232069328918583383451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86343232069328918583383451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9840561853898335944487988 : Int) * 86343232069328918583383451 = (9840561853898335944487988 : Int) * 86343232069328918583383451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH5)) = q11EdgeS001G031082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 4 1 q11EdgeS001G031082E2LogH5 q11EdgeS001G031082E2LogH4 q11EdgeS001G031082E2LogH5_exact hBridge32
theorem q11EdgeS001G031082E2LogH3_exact : hsum (q11EdgeS001G031082E2LogY ^ 2) 3 3 = q11EdgeS001G031082E2LogH3 := by
  have hBridge1 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt2 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge6 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge8 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E2LogH3 = N3.frac (8577118308356562041043044887637938370149183486375) (58570231278614959209207782074905416946641984629277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E2LogH4 = N3.frac (9840561853898335944487988) (86343232069328918583383451) := rfl
  have hInt19 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86343232069328918583383451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8367175896944994172743968867843630992377426375611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27429933527853147123561 : Int) * (9840561853898335944487988 : Int) * (8367175896944994172743968867843630992377426375611 : Int) = (29991773058795409757010859970615339681679587252 : Int) * 872153859286150692761449 * 86343232069328918583383451 := rfl
  have hBridge23 : ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH4) = N3.frac (29991773058795409757010859970615339681679587252) (8367175896944994172743968867843630992377426375611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8367175896944994172743968867843630992377426375611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58570231278614959209207782074905416946641984629277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8367175896944994172743968867843630992377426375611 + (29991773058795409757010859970615339681679587252 : Int) * 7) * (58570231278614959209207782074905416946641984629277 : Int) = (8577118308356562041043044887637938370149183486375 : Int) * 7 * 8367175896944994172743968867843630992377426375611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH4)) = N3.frac (8577118308356562041043044887637938370149183486375) (58570231278614959209207782074905416946641984629277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58570231278614959209207782074905416946641984629277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58570231278614959209207782074905416946641984629277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8577118308356562041043044887637938370149183486375 : Int) * 58570231278614959209207782074905416946641984629277 = (8577118308356562041043044887637938370149183486375 : Int) * 58570231278614959209207782074905416946641984629277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH4)) = q11EdgeS001G031082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 3 2 q11EdgeS001G031082E2LogH4 q11EdgeS001G031082E2LogH3 q11EdgeS001G031082E2LogH4_exact hBridge32
theorem q11EdgeS001G031082E2LogH2_exact : hsum (q11EdgeS001G031082E2LogY ^ 2) 2 4 = q11EdgeS001G031082E2LogH2 := by
  have hBridge1 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt2 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge6 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge8 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E2LogH2 = N3.frac (52258602174220216751078509676336751869962182021190912379429962728087249248) (255411266244632265525060574427982240687146206664137028682337847818311711865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E2LogH3 = N3.frac (8577118308356562041043044887637938370149183486375) (58570231278614959209207782074905416946641984629277) := rfl
  have hInt19 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58570231278614959209207782074905416946641984629277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51082253248926453105012114885596448137429241332827405736467569563662342373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27429933527853147123561 : Int) * (8577118308356562041043044887637938370149183486375 : Int) * (51082253248926453105012114885596448137429241332827405736467569563662342373 : Int) = (235269785058752729213278958148060746506588137672701328592478632884981375 : Int) * 872153859286150692761449 * 58570231278614959209207782074905416946641984629277 := rfl
  have hBridge23 : ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH3) = N3.frac (235269785058752729213278958148060746506588137672701328592478632884981375) (51082253248926453105012114885596448137429241332827405736467569563662342373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51082253248926453105012114885596448137429241332827405736467569563662342373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (255411266244632265525060574427982240687146206664137028682337847818311711865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51082253248926453105012114885596448137429241332827405736467569563662342373 + (235269785058752729213278958148060746506588137672701328592478632884981375 : Int) * 5) * (255411266244632265525060574427982240687146206664137028682337847818311711865 : Int) = (52258602174220216751078509676336751869962182021190912379429962728087249248 : Int) * 5 * 51082253248926453105012114885596448137429241332827405736467569563662342373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH3)) = N3.frac (52258602174220216751078509676336751869962182021190912379429962728087249248) (255411266244632265525060574427982240687146206664137028682337847818311711865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255411266244632265525060574427982240687146206664137028682337847818311711865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255411266244632265525060574427982240687146206664137028682337847818311711865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52258602174220216751078509676336751869962182021190912379429962728087249248 : Int) * 255411266244632265525060574427982240687146206664137028682337847818311711865 = (52258602174220216751078509676336751869962182021190912379429962728087249248 : Int) * 255411266244632265525060574427982240687146206664137028682337847818311711865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH3)) = q11EdgeS001G031082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 2 3 q11EdgeS001G031082E2LogH3 q11EdgeS001G031082E2LogH2 q11EdgeS001G031082E2LogH3_exact hBridge32
theorem q11EdgeS001G031082E2LogH1_exact : hsum (q11EdgeS001G031082E2LogY ^ 2) 1 5 = q11EdgeS001G031082E2LogH1 := by
  have hBridge1 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt2 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge6 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge8 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E2LogH1 = N3.frac (227058271512110726672578268605822749368842862530720485967559679622453584097059632984606111448888769) (668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E2LogH2 = N3.frac (52258602174220216751078509676336751869962182021190912379429962728087249248) (255411266244632265525060574427982240687146206664137028682337847818311711865) := rfl
  have hInt19 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (255411266244632265525060574427982240687146206664137028682337847818311711865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222757921560418579188574658532354249465037847513288718201199253374970590052093895540279995267892385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27429933527853147123561 : Int) * (52258602174220216751078509676336751869962182021190912379429962728087249248 : Int) * (222757921560418579188574658532354249465037847513288718201199253374970590052093895540279995267892385 : Int) = (1433449983897382494667870024489499967935005005810589255453475415827664681655245814775372060332128 : Int) * 872153859286150692761449 * 255411266244632265525060574427982240687146206664137028682337847818311711865 := rfl
  have hBridge23 : ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH2) = N3.frac (1433449983897382494667870024489499967935005005810589255453475415827664681655245814775372060332128) (222757921560418579188574658532354249465037847513288718201199253374970590052093895540279995267892385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222757921560418579188574658532354249465037847513288718201199253374970590052093895540279995267892385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 222757921560418579188574658532354249465037847513288718201199253374970590052093895540279995267892385 + (1433449983897382494667870024489499967935005005810589255453475415827664681655245814775372060332128 : Int) * 3) * (668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155 : Int) = (227058271512110726672578268605822749368842862530720485967559679622453584097059632984606111448888769 : Int) * 3 * 222757921560418579188574658532354249465037847513288718201199253374970590052093895540279995267892385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH2)) = N3.frac (227058271512110726672578268605822749368842862530720485967559679622453584097059632984606111448888769) (668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227058271512110726672578268605822749368842862530720485967559679622453584097059632984606111448888769 : Int) * 668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155 = (227058271512110726672578268605822749368842862530720485967559679622453584097059632984606111448888769 : Int) * 668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH2)) = q11EdgeS001G031082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 1 4 q11EdgeS001G031082E2LogH2 q11EdgeS001G031082E2LogH1 q11EdgeS001G031082E2LogH2_exact hBridge32
theorem q11EdgeS001G031082E2LogH0_exact : hsum (q11EdgeS001G031082E2LogY ^ 2) 0 6 = q11EdgeS001G031082E2LogH0 := by
  have hBridge1 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt2 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge6 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge8 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G031082E2LogH0 = N3.frac (196355245406989508773664695879992942966855447738960765747331246391794862851841425142192520792677653443732528168135871394668) (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G031082E2LogH1 = N3.frac (227058271512110726672578268605822749368842862530720485967559679622453584097059632984606111448888769) (668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155) := rfl
  have hInt19 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (27429933527853147123561 : Int) * (227058271512110726672578268605822749368842862530720485967559679622453584097059632984606111448888769 : Int) * (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 : Int) = (2076064431508809706437925872666304203616145410828635613970129272683145957684583010221467896879891884354019702114062728803 : Int) * 872153859286150692761449 * 668273764681255737565723975597062748395113542539866154603597760124911770156281686620839985803677155 := rfl
  have hBridge23 : ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH1) = N3.frac (2076064431508809706437925872666304203616145410828635613970129272683145957684583010221467896879891884354019702114062728803) (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 + (2076064431508809706437925872666304203616145410828635613970129272683145957684583010221467896879891884354019702114062728803 : Int) * 1) * (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 : Int) = (196355245406989508773664695879992942966855447738960765747331246391794862851841425142192520792677653443732528168135871394668 : Int) * 1 * 194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH1)) = N3.frac (196355245406989508773664695879992942966855447738960765747331246391794862851841425142192520792677653443732528168135871394668) (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196355245406989508773664695879992942966855447738960765747331246391794862851841425142192520792677653443732528168135871394668 : Int) * 194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 = (196355245406989508773664695879992942966855447738960765747331246391794862851841425142192520792677653443732528168135871394668 : Int) * 194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G031082E2LogY ^ 2) * q11EdgeS001G031082E2LogH1)) = q11EdgeS001G031082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 0 5 q11EdgeS001G031082E2LogH1 q11EdgeS001G031082E2LogH0 q11EdgeS001G031082E2LogH1_exact hBridge32
theorem q11EdgeS001G031082E2LogP0_exact : (q11EdgeS001G031082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G031082E2LogP0 := by
  have hBridge1 : q11EdgeS001G031082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G031082E2LogP1_exact : (q11EdgeS001G031082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G031082E2LogP1 := by
  have hBridge1 : q11EdgeS001G031082E2LogP1 = N3.frac (27429933527853147123561) (872153859286150692761449) := rfl
  have hBridge2 : q11EdgeS001G031082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt4 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge8 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge10 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (27429933527853147123561 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 1 * 872153859286150692761449 := rfl
  have hBridge15 : (q11EdgeS001G031082E2LogP0 * (q11EdgeS001G031082E2LogY ^ 2)) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27429933527853147123561 : Int) * 872153859286150692761449 = (27429933527853147123561 : Int) * 872153859286150692761449 := rfl
  have hBridge19 : (q11EdgeS001G031082E2LogP0 * (q11EdgeS001G031082E2LogY ^ 2)) = q11EdgeS001G031082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 0 q11EdgeS001G031082E2LogP0 q11EdgeS001G031082E2LogP1 q11EdgeS001G031082E2LogP0_exact hBridge19
theorem q11EdgeS001G031082E2LogP2_exact : (q11EdgeS001G031082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G031082E2LogP2 := by
  have hBridge1 : q11EdgeS001G031082E2LogP2 = N3.frac (752401253342442197505786831073734408201320721) (760652354267726742976724442531239181125220579601) := rfl
  have hBridge2 : q11EdgeS001G031082E2LogP1 = N3.frac (27429933527853147123561) (872153859286150692761449) := rfl
  have hBridge3 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt4 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge8 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge10 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge9.trans hBridge8
  have hInt11 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (760652354267726742976724442531239181125220579601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27429933527853147123561 : Int) * (27429933527853147123561 : Int) * (760652354267726742976724442531239181125220579601 : Int) = (752401253342442197505786831073734408201320721 : Int) * 872153859286150692761449 * 872153859286150692761449 := rfl
  have hBridge15 : (q11EdgeS001G031082E2LogP1 * (q11EdgeS001G031082E2LogY ^ 2)) = N3.frac (752401253342442197505786831073734408201320721) (760652354267726742976724442531239181125220579601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (760652354267726742976724442531239181125220579601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (760652354267726742976724442531239181125220579601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (752401253342442197505786831073734408201320721 : Int) * 760652354267726742976724442531239181125220579601 = (752401253342442197505786831073734408201320721 : Int) * 760652354267726742976724442531239181125220579601 := rfl
  have hBridge19 : (q11EdgeS001G031082E2LogP1 * (q11EdgeS001G031082E2LogY ^ 2)) = q11EdgeS001G031082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 1 q11EdgeS001G031082E2LogP1 q11EdgeS001G031082E2LogP2 q11EdgeS001G031082E2LogP1_exact hBridge19
theorem q11EdgeS001G031082E2LogP3_exact : (q11EdgeS001G031082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G031082E2LogP3 := by
  have hBridge1 : q11EdgeS001G031082E2LogP3 = N3.frac (20638316365456585010476333771905482736197500934093142347922376607481) (663405886349694196168988505007746079706873264062693580993085319008601849) := rfl
  have hBridge2 : q11EdgeS001G031082E2LogP2 = N3.frac (752401253342442197505786831073734408201320721) (760652354267726742976724442531239181125220579601) := rfl
  have hBridge3 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt4 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge8 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge10 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge9.trans hBridge8
  have hInt11 : (760652354267726742976724442531239181125220579601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (663405886349694196168988505007746079706873264062693580993085319008601849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (752401253342442197505786831073734408201320721 : Int) * (27429933527853147123561 : Int) * (663405886349694196168988505007746079706873264062693580993085319008601849 : Int) = (20638316365456585010476333771905482736197500934093142347922376607481 : Int) * 760652354267726742976724442531239181125220579601 * 872153859286150692761449 := rfl
  have hBridge15 : (q11EdgeS001G031082E2LogP2 * (q11EdgeS001G031082E2LogY ^ 2)) = N3.frac (20638316365456585010476333771905482736197500934093142347922376607481) (663405886349694196168988505007746079706873264062693580993085319008601849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (663405886349694196168988505007746079706873264062693580993085319008601849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (663405886349694196168988505007746079706873264062693580993085319008601849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20638316365456585010476333771905482736197500934093142347922376607481 : Int) * 663405886349694196168988505007746079706873264062693580993085319008601849 = (20638316365456585010476333771905482736197500934093142347922376607481 : Int) * 663405886349694196168988505007746079706873264062693580993085319008601849 := rfl
  have hBridge19 : (q11EdgeS001G031082E2LogP2 * (q11EdgeS001G031082E2LogY ^ 2)) = q11EdgeS001G031082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 2 q11EdgeS001G031082E2LogP2 q11EdgeS001G031082E2LogP3 q11EdgeS001G031082E2LogP2_exact hBridge19
theorem q11EdgeS001G031082E2LogP4_exact : (q11EdgeS001G031082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G031082E2LogP4 := by
  have hBridge1 : q11EdgeS001G031082E2LogP4 = N3.frac (566107646031277886084121631534146524788709651436047344326777671931249294402666368703959841) (578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201) := rfl
  have hBridge2 : q11EdgeS001G031082E2LogP3 = N3.frac (20638316365456585010476333771905482736197500934093142347922376607481) (663405886349694196168988505007746079706873264062693580993085319008601849) := rfl
  have hBridge3 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt4 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge8 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge10 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge9.trans hBridge8
  have hInt11 : (663405886349694196168988505007746079706873264062693580993085319008601849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20638316365456585010476333771905482736197500934093142347922376607481 : Int) * (27429933527853147123561 : Int) * (578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201 : Int) = (566107646031277886084121631534146524788709651436047344326777671931249294402666368703959841 : Int) * 663405886349694196168988505007746079706873264062693580993085319008601849 * 872153859286150692761449 := rfl
  have hBridge15 : (q11EdgeS001G031082E2LogP3 * (q11EdgeS001G031082E2LogY ^ 2)) = N3.frac (566107646031277886084121631534146524788709651436047344326777671931249294402666368703959841) (578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (566107646031277886084121631534146524788709651436047344326777671931249294402666368703959841 : Int) * 578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201 = (566107646031277886084121631534146524788709651436047344326777671931249294402666368703959841 : Int) * 578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201 := rfl
  have hBridge19 : (q11EdgeS001G031082E2LogP3 * (q11EdgeS001G031082E2LogY ^ 2)) = q11EdgeS001G031082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 3 q11EdgeS001G031082E2LogP3 q11EdgeS001G031082E2LogP4 q11EdgeS001G031082E2LogP3_exact hBridge19
theorem q11EdgeS001G031082E2LogP5_exact : (q11EdgeS001G031082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G031082E2LogP5 := by
  have hBridge1 : q11EdgeS001G031082E2LogP5 = N3.frac (15528295100247370887990008169114163205650978878168710768919854831941785162366897128376937250456025616899608913801) (504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249) := rfl
  have hBridge2 : q11EdgeS001G031082E2LogP4 = N3.frac (566107646031277886084121631534146524788709651436047344326777671931249294402666368703959841) (578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201) := rfl
  have hBridge3 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt4 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge8 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge10 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge9.trans hBridge8
  have hInt11 : (578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566107646031277886084121631534146524788709651436047344326777671931249294402666368703959841 : Int) * (27429933527853147123561 : Int) * (504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249 : Int) = (15528295100247370887990008169114163205650978878168710768919854831941785162366897128376937250456025616899608913801 : Int) * 578592004053035270619674437746374673935163240294256410912205852922001532602841287117610377319201 * 872153859286150692761449 := rfl
  have hBridge15 : (q11EdgeS001G031082E2LogP4 * (q11EdgeS001G031082E2LogY ^ 2)) = N3.frac (15528295100247370887990008169114163205650978878168710768919854831941785162366897128376937250456025616899608913801) (504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15528295100247370887990008169114163205650978878168710768919854831941785162366897128376937250456025616899608913801 : Int) * 504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249 = (15528295100247370887990008169114163205650978878168710768919854831941785162366897128376937250456025616899608913801 : Int) * 504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249 := rfl
  have hBridge19 : (q11EdgeS001G031082E2LogP4 * (q11EdgeS001G031082E2LogY ^ 2)) = q11EdgeS001G031082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 4 q11EdgeS001G031082E2LogP4 q11EdgeS001G031082E2LogP5 q11EdgeS001G031082E2LogP4_exact hBridge19
theorem q11EdgeS001G031082E2LogP6_exact : (q11EdgeS001G031082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G031082E2LogP6 := by
  have hBridge1 : q11EdgeS001G031082E2LogP6 = N3.frac (425940102400673105012663301331629876995624221770975403413174277882428662046251711292103321811458508071962990828436134801842158745165361) (440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801) := rfl
  have hBridge2 : q11EdgeS001G031082E2LogP5 = N3.frac (15528295100247370887990008169114163205650978878168710768919854831941785162366897128376937250456025616899608913801) (504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249) := rfl
  have hBridge3 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hInt4 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge8 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge10 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge9.trans hBridge8
  have hInt11 : (504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15528295100247370887990008169114163205650978878168710768919854831941785162366897128376937250456025616899608913801 : Int) * (27429933527853147123561 : Int) * (440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801 : Int) = (425940102400673105012663301331629876995624221770975403413174277882428662046251711292103321811458508071962990828436134801842158745165361 : Int) * 504621249286962854720069532486562698086335850202940597748989914595095368556251538005119617911163017037346775236420282249 * 872153859286150692761449 := rfl
  have hBridge15 : (q11EdgeS001G031082E2LogP5 * (q11EdgeS001G031082E2LogY ^ 2)) = N3.frac (425940102400673105012663301331629876995624221770975403413174277882428662046251711292103321811458508071962990828436134801842158745165361) (440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (425940102400673105012663301331629876995624221770975403413174277882428662046251711292103321811458508071962990828436134801842158745165361 : Int) * 440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801 = (425940102400673105012663301331629876995624221770975403413174277882428662046251711292103321811458508071962990828436134801842158745165361 : Int) * 440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801 := rfl
  have hBridge19 : (q11EdgeS001G031082E2LogP5 * (q11EdgeS001G031082E2LogY ^ 2)) = q11EdgeS001G031082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2LogY ^ 2) 5 q11EdgeS001G031082E2LogP5 q11EdgeS001G031082E2LogP6 q11EdgeS001G031082E2LogP5_exact hBridge19
def q11EdgeS001G031082E2LogPositive : QI := ⟨((-1918397095741 : Rat) / 1099511627776), ((-1918397094959 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082E2LogPositive_exact : logPos q11EdgeS001G031082E2LogArgument q11EdgeS001G031082E2LogK = q11EdgeS001G031082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G031082E2LogArgument q11EdgeS001G031082E2LogK q11EdgeS001G031082E2LogDown q11EdgeS001G031082E2LogUp q11EdgeS001G031082E2LogY q11EdgeS001G031082E2LogH0 q11EdgeS001G031082E2LogP6 q11EdgeS001G031082E2LogPositive
    q11EdgeS001G031082E2LogDown_exact q11EdgeS001G031082E2LogUp_exact q11EdgeS001G031082E2LogY_exact q11EdgeS001G031082E2LogH0_exact q11EdgeS001G031082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E2LogDown = N3.frac (384135967469) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G031082E2LogUp = N3.frac (768271934939) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G031082E2LogY = N3.frac (-165619846419) (933891781357) := rfl
  have hBridge7 : q11EdgeS001G031082E2LogH0 = N3.frac (196355245406989508773664695879992942966855447738960765747331246391794862851841425142192520792677653443732528168135871394668) (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865) := rfl
  have hBridge8 : q11EdgeS001G031082E2LogP6 = N3.frac (425940102400673105012663301331629876995624221770975403413174277882428662046251711292103321811458508071962990828436134801842158745165361) (440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (384135967469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384135967468 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G031082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (933891781357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933891781356 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-165619846419 : Int) * 1 < (0 : Int) * 933891781357 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165619846418 rfl
  have hBridge16 : q11EdgeS001G031082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G031082E2LogY) = N3.frac (165619846419) (933891781357) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-165619846419) (933891781357))
  have hInt18 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-165619846419 : Int) * (196355245406989508773664695879992942966855447738960765747331246391794862851841425142192520792677653443732528168135871394668 : Int) * (181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805 : Int) = (-32520325587870657592238599963446773268974425461900162825739636786528913087275145183392010530613737103124287773321254429909649495493892 : Int) * 933891781357 * 194279180975480699067226770007326638763239302328132130133361117119111716894156842131971052895797761559378508466021808665865 := rfl
  have hBridge22 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0) = N3.frac (-32520325587870657592238599963446773268974425461900162825739636786528913087275145183392010530613737103124287773321254429909649495493892) (181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-32520325587870657592238599963446773268974425461900162825739636786528913087275145183392010530613737103124287773321254429909649495493892 : Int) * (181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805 : Int) = (-65040651175741315184477199926893546537948850923800325651479273573057826174550290366784021061227474206248575546642508859819298990987784 : Int) * 1 * 181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0)) = N3.frac (-65040651175741315184477199926893546537948850923800325651479273573057826174550290366784021061227474206248575546642508859819298990987784) (181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (411012655798197031505804479556139277997661758987492331793682227597556984567530344877362398607979228381389586999570999864490135282060999239526069350394692957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (165619846419 : Int) * (425940102400673105012663301331629876995624221770975403413174277882428662046251711292103321811458508071962990828436134801842158745165361 : Int) * (411012655798197031505804479556139277997661758987492331793682227597556984567530344877362398607979228381389586999570999864490135282060999239526069350394692957 : Int) = (70544134343292612854421155016702058414967144744745342505116492304169063546823862698814080205893490981269382340857498223831079329653704847578692259 : Int) * 933891781357 * 440107370043423372199377280611233464554338349125693334649670406648138869737140098442737428335844800057719956932531324247275340916383653806218801 := rfl
  have hBridge32 : ((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) = N3.frac (70544134343292612854421155016702058414967144744745342505116492304169063546823862698814080205893490981269382340857498223831079329653704847578692259) (411012655798197031505804479556139277997661758987492331793682227597556984567530344877362398607979228381389586999570999864490135282060999239526069350394692957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (933891781357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-165619846419 : Int) * (-165619846419 : Int) * (872153859286150692761449 : Int) = (27429933527853147123561 : Int) * 933891781357 * 933891781357 := rfl
  have hBridge37 : (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) = N3.frac (27429933527853147123561) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G031082E2LogY ^ 2) = (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogY) := pow_two q11EdgeS001G031082E2LogY
  have hBridge39 : (q11EdgeS001G031082E2LogY ^ 2) = N3.frac (27429933527853147123561) (872153859286150692761449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 872153859286150692761449 - (27429933527853147123561 : Int) * 1) * (872153859286150692761449 : Int) = (844723925758297545637888 : Int) * 1 * 872153859286150692761449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2)) = N3.frac (844723925758297545637888) (872153859286150692761449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (411012655798197031505804479556139277997661758987492331793682227597556984567530344877362398607979228381389586999570999864490135282060999239526069350394692957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (872153859286150692761449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (398085980409890399191484782024284411759707243232712728667363199184972880871546854160620844549428938912116560805596679359437668831318105789847955464974761984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (844723925758297545637888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (70544134343292612854421155016702058414967144744745342505116492304169063546823862698814080205893490981269382340857498223831079329653704847578692259 : Int) * 872153859286150692761449 * (398085980409890399191484782024284411759707243232712728667363199184972880871546854160620844549428938912116560805596679359437668831318105789847955464974761984 : Int) = (70544134343292612854421155016702058414967144744745342505116492304169063546823862698814080205893490981269382340857498223831079329653704847578692259 : Int) * 411012655798197031505804479556139277997661758987492331793682227597556984567530344877362398607979228381389586999570999864490135282060999239526069350394692957 * (844723925758297545637888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2))) = N3.frac (70544134343292612854421155016702058414967144744745342505116492304169063546823862698814080205893490981269382340857498223831079329653704847578692259) (398085980409890399191484782024284411759707243232712728667363199184972880871546854160620844549428938912116560805596679359437668831318105789847955464974761984) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (398085980409890399191484782024284411759707243232712728667363199184972880871546854160620844549428938912116560805596679359437668831318105789847955464974761984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (199042990204945199595742391012142205879853621616356364333681599592486440435773427080310422274714469456058280402798339679718834415659052894923977732487380992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (70544134343292612854421155016702058414967144744745342505116492304169063546823862698814080205893490981269382340857498223831079329653704847578692259 : Int) * (199042990204945199595742391012142205879853621616356364333681599592486440435773427080310422274714469456058280402798339679718834415659052894923977732487380992 : Int) = (70544134343292612854421155016702058414967144744745342505116492304169063546823862698814080205893490981269382340857498223831079329653704847578692259 : Int) * 1 * 398085980409890399191484782024284411759707243232712728667363199184972880871546854160620844549428938912116560805596679359437668831318105789847955464974761984 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2)))) = N3.frac (70544134343292612854421155016702058414967144744745342505116492304169063546823862698814080205893490981269382340857498223831079329653704847578692259) (199042990204945199595742391012142205879853621616356364333681599592486440435773427080310422274714469456058280402798339679718834415659052894923977732487380992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G031082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G031082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G031082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G031082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((768271934939 : Int) * 549755813888 - (384135967469 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G031082E2LogUp - q11EdgeS001G031082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (768271934938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (384135967469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (768271934938 : Int) = (1 : Int) * 1099511627776 * (384135967469 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G031082E2LogUp - q11EdgeS001G031082E2LogDown) / q11EdgeS001G031082E2LogDown) = N3.frac (1) (768271934938) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (199042990204945199595742391012142205879853621616356364333681599592486440435773427080310422274714469456058280402798339679718834415659052894923977732487380992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-65040651175741315184477199926893546537948850923800325651479273573057826174550290366784021061227474206248575546642508859819298990987784 : Int) * 199042990204945199595742391012142205879853621616356364333681599592486440435773427080310422274714469456058280402798339679718834415659052894923977732487380992 - (70544134343292612854421155016702058414967144744745342505116492304169063546823862698814080205893490981269382340857498223831079329653704847578692259 : Int) * 181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805) * (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 : Int) = (-27470697124683609072441822524905538962500123852076661029568776693760140575173986955871399731605293712660379160424847310807822743052045935712489729794544299811 : Int) * 181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805 * 199042990204945199595742391012142205879853621616356364333681599592486440435773427080310422274714469456058280402798339679718834415659052894923977732487380992 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2))))) = N3.frac (-27470697124683609072441822524905538962500123852076661029568776693760140575173986955871399731605293712660379160424847310807822743052045935712489729794544299811) (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G031082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-27470697124683609072441822524905538962500123852076661029568776693760140575173986955871399731605293712660379160424847310807822743052045935712489729794544299811 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920) * (7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000 : Int) = (-12751062820165930987298264767693046681622618189340619776124470764407978704524972626962047880550387130940615217249174993496511162562636425182918374949797331063408963972695987 : Int) * 76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2))))) + ((q11EdgeS001G031082E2LogK : Rat) * L2.hi)) = N3.frac (-12751062820165930987298264767693046681622618189340619776124470764407978704524972626962047880550387130940615217249174993496511162562636425182918374949797331063408963972695987) (7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (199042990204945199595742391012142205879853621616356364333681599592486440435773427080310422274714469456058280402798339679718834415659052894923977732487380992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-65040651175741315184477199926893546537948850923800325651479273573057826174550290366784021061227474206248575546642508859819298990987784 : Int) * 199042990204945199595742391012142205879853621616356364333681599592486440435773427080310422274714469456058280402798339679718834415659052894923977732487380992 + (70544134343292612854421155016702058414967144744745342505116492304169063546823862698814080205893490981269382340857498223831079329653704847578692259 : Int) * 181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805) * (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 : Int) = (-27470697070364625628106510627001249599639538872551959576114862964820441500963808024817025453518451954122391104847422908347549110702114851879136997158951260381 : Int) * 181435730401770654991264056540019614615960799418893192344711551640126749239774804723176276270415444842301133401154812402175684449278805 * 199042990204945199595742391012142205879853621616356364333681599592486440435773427080310422274714469456058280402798339679718834415659052894923977732487380992 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2))))) = N3.frac (-27470697070364625628106510627001249599639538872551959576114862964820441500963808024817025453518451954122391104847422908347549110702114851879136997158951260381) (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (768271934938 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27470697070364625628106510627001249599639538872551959576114862964820441500963808024817025453518451954122391104847422908347549110702114851879136997158951260381 : Int) * 768271934938 + (1 : Int) * 76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920) * (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 : Int) = (-27470697070264880280471121455330212378706459940075277946275226220418832070839294802509233370486025913824855720792258076943812385210868802092760262661548216541 : Int) * 76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 * 768271934938 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2))))) + ((q11EdgeS001G031082E2LogUp - q11EdgeS001G031082E2LogDown) / q11EdgeS001G031082E2LogDown)) = N3.frac (-27470697070264880280471121455330212378706459940075277946275226220418832070839294802509233370486025913824855720792258076943812385210868802092760262661548216541) (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G031082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27470697070264880280471121455330212378706459940075277946275226220418832070839294802509233370486025913824855720792258076943812385210868802092760262661548216541 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920) * (7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000 : Int) = (-12751062814976156589245671138615790060501937804410892929255856781064291369999709128174322344179650690502596183360918980070190587444444529204647561042836504761920901795608653 : Int) * 76631551228903901844360820539674749263743644322297200268467415843107279567772769425919512575765070740582437955077360776691751250028735364545731427007641681920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2))))) + ((q11EdgeS001G031082E2LogUp - q11EdgeS001G031082E2LogDown) / q11EdgeS001G031082E2LogDown)) + ((q11EdgeS001G031082E2LogK : Rat) * L2.lo)) = N3.frac (-12751062814976156589245671138615790060501937804410892929255856781064291369999709128174322344179650690502596183360918980070190587444444529204647561042836504761920901795608653) (7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1918397095741 : Int) * 7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000 ≤ (-12751062820165930987298264767693046681622618189340619776124470764407978704524972626962047880550387130940615217249174993496511162562636425182918374949797331063408963972695987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3394968662858773951005506888763934576376509154143271864533465374726973439742020471710482710805724128856313200034725963547210250382379311508757746658712950791295714447065088 rfl
  have hInt115 : (-12751062820165930987298264767693046681622618189340619776124470764407978704524972626962047880550387130940615217249174993496511162562636425182918374949797331063408963972695987 : Int) * 1099511627776 < ((-1918397095741 : Int)+1) * 7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3913185560478771619783908522200530494704999894537720287534426303425805144525859913299236429796871271055799794643519654957480992792053000936475734463079049208704285552934911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2))))) + ((q11EdgeS001G031082E2LogK : Rat) * L2.hi))) = N3.frac (-1918397095741) 1099511627776 := root129_rdn_cert (-1918397095741 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1918397094959 : Int)-1) * 7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000 < (-12751062814976156589245671138615790060501937804410892929255856781064291369999709128174322344179650690502596183360918980070190587444444529204647561042836504761920901795608653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1943816429253468729853663274389705432436166905846050330723077175274012873936546962830948938065095184843340168519144501987004468150953816376285334354293926152488691299254271 rfl
  have hInt119 : (-12751062814976156589245671138615790060501937804410892929255856781064291369999709128174322344179650690502596183360918980070190587444444529204647561042836504761920901795608653 : Int) * 1099511627776 ≤ (-1918397094959 : Int) * 7308154223337545570789415410964465071081509048680992152067891678152778584267880385009719140602595399912112994678245618504691243174432312445233481121792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5364337794084076840935752136574759638645342142834941821344814502878765710331333422178770202537500215068772826159101116517686775023478496068948146767498073847511308700745728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2))))) + ((q11EdgeS001G031082E2LogUp - q11EdgeS001G031082E2LogDown) / q11EdgeS001G031082E2LogDown)) + ((q11EdgeS001G031082E2LogK : Rat) * L2.lo))) = N3.frac (-1918397094959) 1099511627776 := root129_rup_cert (-1918397094959 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G031082E2LogPositive.lo = N3.frac (-1918397095741) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G031082E2LogPositive.hi = N3.frac (-1918397094959) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1918397095741 : Int) * 1099511627776 = (-1918397095741 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2))))) + ((q11EdgeS001G031082E2LogK : Rat) * L2.hi))) = q11EdgeS001G031082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1918397094959 : Int) * 1099511627776 = (-1918397094959 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G031082E2LogY * q11EdgeS001G031082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G031082E2LogY) * q11EdgeS001G031082E2LogP6) / ((1 : Rat) - (q11EdgeS001G031082E2LogY ^ 2))))) + ((q11EdgeS001G031082E2LogUp - q11EdgeS001G031082E2LogDown) / q11EdgeS001G031082E2LogDown)) + ((q11EdgeS001G031082E2LogK : Rat) * L2.lo))) = q11EdgeS001G031082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G031082E2LogValue : QI := ⟨((-1918397095741 : Rat) / 1099511627776), ((-1918397094959 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G031082E2LogValue_exact : logI q11EdgeS001G031082E2LogArgument = q11EdgeS001G031082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G031082E2LogArgument q11EdgeS001G031082E2LogK q11EdgeS001G031082E2LogPositive q11EdgeS001G031082E2LogValue q11EdgeS001G031082E2LogK_exact q11EdgeS001G031082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E2LogArgument = N3.frac (7029568242670420675590050952375370487281) (40241438842493829491079455484582025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40241438842493829491079455484582025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40241438842493829491079455484582024999999 rfl
  have hInt7 : (0 : Int) * 40241438842493829491079455484582025000000 < (7029568242670420675590050952375370487281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7029568242670420675590050952375370487280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G031082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082E2LogPositive.lo = N3.frac (-1918397095741) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G031082E2LogPositive.hi = N3.frac (-1918397094959) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G031082E2LogValue.lo = N3.frac (-1918397095741) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G031082E2LogValue.hi = N3.frac (-1918397094959) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1918397095741 : Int) * 1099511627776 = (-1918397095741 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G031082E2LogPositive.lo = q11EdgeS001G031082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1918397094959 : Int) * 1099511627776 = (-1918397094959 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G031082E2LogPositive.hi = q11EdgeS001G031082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G031082E2AtanMagnitude : Rat := ((79984098066843240409 : Rat) / 25141843590000000000)
def q11EdgeS001G031082E2AtanReduced : Rat := ((25141843590000000000 : Rat) / 79984098066843240409)
def q11EdgeS001G031082E2AtanRatio : Rat := ((20583276293156759591 : Rat) / 345078235857372961636)
def q11EdgeS001G031082E2AtanDown : Rat := ((65583827869 : Rat) / 1099511627776)
def q11EdgeS001G031082E2AtanUp : Rat := ((32791913935 : Rat) / 549755813888)
def q11EdgeS001G031082E2AtanIndex : Nat := 1
theorem q11EdgeS001G031082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G031082E2AtanArgument = q11EdgeS001G031082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G031082E2AtanArgument = N3.frac (79984098066843240409) (25141843590000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (0 : Int) * 25141843590000000000 ≤ (79984098066843240409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79984098066843240409 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G031082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G031082E2AtanMagnitude = N3.frac (79984098066843240409) (25141843590000000000) := rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79984098066843240409 : Int) * 25141843590000000000 = (79984098066843240409 : Int) * 25141843590000000000 := rfl
  have hBridge11 : q11EdgeS001G031082E2AtanArgument = q11EdgeS001G031082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G031082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G031082E2AtanMagnitude = q11EdgeS001G031082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G031082E2AtanMagnitude = N3.frac (79984098066843240409) (25141843590000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt5 : (1 : Int) * 25141843590000000000 < (79984098066843240409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54842254476843240408 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G031082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25141843590000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79984098066843240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79984098066843240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25141843590000000000 * (79984098066843240409 : Int) = (25141843590000000000 : Int) * 1 * (79984098066843240409 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G031082E2AtanMagnitude) = N3.frac (25141843590000000000) (79984098066843240409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G031082E2AtanReduced = N3.frac (25141843590000000000) (79984098066843240409) := rfl
  have hInt14 : (79984098066843240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79984098066843240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25141843590000000000 : Int) * 79984098066843240409 = (25141843590000000000 : Int) * 79984098066843240409 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G031082E2AtanMagnitude) = q11EdgeS001G031082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G031082E2AtanIndex_exact : atIdx q11EdgeS001G031082E2AtanReduced = q11EdgeS001G031082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G031082E2AtanReduced = N3.frac (25141843590000000000) (79984098066843240409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (79984098066843240409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79984098066843240408 rfl
  have hInt12 : (1 : Int) * 79984098066843240409 ≤ (25141843590000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121150650653156759591 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G031082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (79984098066843240409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79984098066843240408 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (25141843590000000000 : Int) * 8 < (3 : Int) * 79984098066843240409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38817545480529721226 rfl
  have hBridge25 : q11EdgeS001G031082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G031082E2AtanIndex]
theorem q11EdgeS001G031082E2AtanRatio_exact : (q11EdgeS001G031082E2AtanReduced - (q11EdgeS001G031082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G031082E2AtanReduced * ((q11EdgeS001G031082E2AtanIndex : Rat) / 4)) = q11EdgeS001G031082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G031082E2AtanReduced = N3.frac (25141843590000000000) (79984098066843240409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G031082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G031082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G031082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G031082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79984098066843240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319936392267372961636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25141843590000000000 : Int) * 4 - (1 : Int) * 79984098066843240409) * (319936392267372961636 : Int) = (20583276293156759591 : Int) * 79984098066843240409 * 4 := rfl
  have hBridge16 : (q11EdgeS001G031082E2AtanReduced - ((q11EdgeS001G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (20583276293156759591) (319936392267372961636) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79984098066843240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79984098066843240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25141843590000000000 : Int) * (1 : Int) * (79984098066843240409 : Int) = (6285460897500000000 : Int) * 79984098066843240409 * 4 := rfl
  have hBridge22 : (q11EdgeS001G031082E2AtanReduced * ((q11EdgeS001G031082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6285460897500000000) (79984098066843240409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79984098066843240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79984098066843240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 79984098066843240409 + (6285460897500000000 : Int) * 1) * (79984098066843240409 : Int) = (86269558964343240409 : Int) * 1 * 79984098066843240409 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G031082E2AtanReduced * ((q11EdgeS001G031082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (86269558964343240409) (79984098066843240409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (319936392267372961636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79984098066843240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345078235857372961636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86269558964343240409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (20583276293156759591 : Int) * 79984098066843240409 * (345078235857372961636 : Int) = (20583276293156759591 : Int) * 319936392267372961636 * (86269558964343240409 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082E2AtanReduced - ((q11EdgeS001G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082E2AtanReduced * ((q11EdgeS001G031082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (20583276293156759591) (345078235857372961636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G031082E2AtanRatio = N3.frac (20583276293156759591) (345078235857372961636) := rfl
  have hInt35 : (345078235857372961636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (345078235857372961636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (20583276293156759591 : Int) * 345078235857372961636 = (20583276293156759591 : Int) * 345078235857372961636 := rfl
  have hBridge38 : ((q11EdgeS001G031082E2AtanReduced - ((q11EdgeS001G031082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G031082E2AtanReduced * ((q11EdgeS001G031082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G031082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G031082E2AtanDown_exact : rdn q11EdgeS001G031082E2AtanRatio = q11EdgeS001G031082E2AtanDown := by
  have hBridge1 : q11EdgeS001G031082E2AtanRatio = N3.frac (20583276293156759591) (345078235857372961636) := rfl
  have hInt2 : 0 < (345078235857372961636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65583827869 : Int) * 345078235857372961636 ≤ (20583276293156759591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243808156967745365932 rfl
  have hInt4 : (20583276293156759591 : Int) * 1099511627776 < ((65583827869 : Int)+1) * 345078235857372961636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101270078889627595703 rfl
  have hBridge5 : (rdn q11EdgeS001G031082E2AtanRatio) = N3.frac (65583827869) 1099511627776 := root129_rdn_cert (65583827869 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65583827869 : Int) * 1099511627776 = (65583827869 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G031082E2AtanRatio) = q11EdgeS001G031082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G031082E2AtanUp_exact : rup q11EdgeS001G031082E2AtanRatio = q11EdgeS001G031082E2AtanUp := by
  have hBridge1 : q11EdgeS001G031082E2AtanRatio = N3.frac (20583276293156759591) (345078235857372961636) := rfl
  have hInt2 : 0 < (345078235857372961636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65583827870 : Int)-1) * 345078235857372961636 < (20583276293156759591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243808156967745365931 rfl
  have hInt4 : (20583276293156759591 : Int) * 1099511627776 ≤ (65583827870 : Int) * 345078235857372961636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101270078889627595704 rfl
  have hBridge5 : (rup q11EdgeS001G031082E2AtanRatio) = N3.frac (65583827870) 1099511627776 := root129_rup_cert (65583827870 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G031082E2AtanUp = N3.frac (32791913935) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65583827870 : Int) * 549755813888 = (32791913935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G031082E2AtanRatio) = q11EdgeS001G031082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G031082E2AtanH0 : Rat := ((1276700998257654876845861215083571952241831538706053495579138353812291677125664469404831495803581407833201334150296970024459 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G031082E2AtanH1 : Rat := ((351687404248651608386794453265988821185288714161952339726886770823232617318398576241216453472935501 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G031082E2AtanH2 : Rat := ((174474557071320464779219679144740174703647709001965599796057347666421788699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G031082E2AtanH3 : Rat := ((144289437011435162218642148937450019349436871377775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G031082E2AtanH4 : Rat := ((13259472869459365332037487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G031082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G031082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G031082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G031082E2AtanP1 : Rat := ((4301238477950621081161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G031082E2AtanP2 : Rat := ((18500652444202975472577746503541708549107921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G031082E2AtanP3 : Rat := ((79575718160197043929230791405660835874568640327286445523088976281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G031082E2AtanP4 : Rat := ((342274140861193530481676280703990889372817552288055748336905482406877134857644904942241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G031082E2AtanP5 : Rat := ((1472202704679656543290178563597607975890250395265426539028595824831376519223913989180638851169373211678221801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G031082E2AtanP6 : Rat := ((6332294920711113609955255711291280517341137421074337909712965937141454847057122746022831547131755863270743885017699196704580590961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G031082E2AtanH6_exact : hsum (-q11EdgeS001G031082E2AtanDown ^ 2) 6 0 = q11EdgeS001G031082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge8 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (-4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G031082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G031082E2AtanH5_exact : hsum (-q11EdgeS001G031082E2AtanDown ^ 2) 5 1 = q11EdgeS001G031082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge8 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (-4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4301238477950621081161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH6)) = q11EdgeS001G031082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E2AtanDown ^ 2) 5 0 q11EdgeS001G031082E2AtanH6 q11EdgeS001G031082E2AtanH5 q11EdgeS001G031082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7912787ab89248e : q11EdgeS001G031082E2AtanH4 = N3.frac (13259472869459365332037487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanH4_exact : hsum (-q11EdgeS001G031082E2AtanDown ^ 2) 4 2 = q11EdgeS001G031082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge8 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (-4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E2AtanH4 = N3.frac (13259472869459365332037487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7912787ab89248e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4301238477950621081161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4301238477950621081161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH5) = N3.frac (-4301238477950621081161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4301238477950621081161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13259472869459365332037487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH5)) = N3.frac (13259472869459365332037487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13259472869459365332037487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13259472869459365332037487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH5)) = q11EdgeS001G031082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E2AtanDown ^ 2) 4 1 q11EdgeS001G031082E2AtanH5 q11EdgeS001G031082E2AtanH4 q11EdgeS001G031082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b8cb14db29ce04c8 : q11EdgeS001G031082E2AtanH3 = N3.frac (144289437011435162218642148937450019349436871377775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanH3_exact : hsum (-q11EdgeS001G031082E2AtanDown ^ 2) 3 3 = q11EdgeS001G031082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge8 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (-4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E2AtanH3 = N3.frac (144289437011435162218642148937450019349436871377775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b8cb14db29ce04c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E2AtanH4 = N3.frac (13259472869459365332037487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7912787ab89248e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4301238477950621081161 : Int) * (13259472869459365332037487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-57032154903460954788949928780285656642921482407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH4) = N3.frac (-57032154903460954788949928780285656642921482407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-57032154903460954788949928780285656642921482407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144289437011435162218642148937450019349436871377775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH4)) = N3.frac (144289437011435162218642148937450019349436871377775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144289437011435162218642148937450019349436871377775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144289437011435162218642148937450019349436871377775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH4)) = q11EdgeS001G031082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E2AtanDown ^ 2) 3 2 q11EdgeS001G031082E2AtanH4 q11EdgeS001G031082E2AtanH3 q11EdgeS001G031082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_72bb1ffdd19c5b65 : q11EdgeS001G031082E2AtanH2 = N3.frac (174474557071320464779219679144740174703647709001965599796057347666421788699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanH2_exact : hsum (-q11EdgeS001G031082E2AtanDown ^ 2) 2 4 = q11EdgeS001G031082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge8 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (-4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E2AtanH2 = N3.frac (174474557071320464779219679144740174703647709001965599796057347666421788699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72bb1ffdd19c5b65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E2AtanH3 = N3.frac (144289437011435162218642148937450019349436871377775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b8cb14db29ce04c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4301238477950621081161 : Int) * (144289437011435162218642148937450019349436871377775 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-88660468347916769905354685761751672654639357744135411596333252309513825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH3) = N3.frac (-88660468347916769905354685761751672654639357744135411596333252309513825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-88660468347916769905354685761751672654639357744135411596333252309513825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174474557071320464779219679144740174703647709001965599796057347666421788699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH3)) = N3.frac (174474557071320464779219679144740174703647709001965599796057347666421788699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174474557071320464779219679144740174703647709001965599796057347666421788699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174474557071320464779219679144740174703647709001965599796057347666421788699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH3)) = q11EdgeS001G031082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E2AtanDown ^ 2) 2 3 q11EdgeS001G031082E2AtanH3 q11EdgeS001G031082E2AtanH2 q11EdgeS001G031082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4619d1b731e02b3 : q11EdgeS001G031082E2AtanH1 = N3.frac (351687404248651608386794453265988821185288714161952339726886770823232617318398576241216453472935501) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanH1_exact : hsum (-q11EdgeS001G031082E2AtanDown ^ 2) 1 5 = q11EdgeS001G031082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge8 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (-4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E2AtanH1 = N3.frac (351687404248651608386794453265988821185288714161952339726886770823232617318398576241216453472935501) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4619d1b731e02b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E2AtanH2 = N3.frac (174474557071320464779219679144740174703647709001965599796057347666421788699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_72bb1ffdd19c5b65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4301238477950621081161 : Int) * (174474557071320464779219679144740174703647709001965599796057347666421788699 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-750456678298555208384128251987277724157532026895367314375094467433637435407114512572290871599539 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH2) = N3.frac (-750456678298555208384128251987277724157532026895367314375094467433637435407114512572290871599539) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-750456678298555208384128251987277724157532026895367314375094467433637435407114512572290871599539 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351687404248651608386794453265988821185288714161952339726886770823232617318398576241216453472935501 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH2)) = N3.frac (351687404248651608386794453265988821185288714161952339726886770823232617318398576241216453472935501) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351687404248651608386794453265988821185288714161952339726886770823232617318398576241216453472935501 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351687404248651608386794453265988821185288714161952339726886770823232617318398576241216453472935501 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH2)) = q11EdgeS001G031082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E2AtanDown ^ 2) 1 4 q11EdgeS001G031082E2AtanH2 q11EdgeS001G031082E2AtanH1 q11EdgeS001G031082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c9422697e5498687 : q11EdgeS001G031082E2AtanH0 = N3.frac (1276700998257654876845861215083571952241831538706053495579138353812291677125664469404831495803581407833201334150296970024459) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanH0_exact : hsum (-q11EdgeS001G031082E2AtanDown ^ 2) 0 6 = q11EdgeS001G031082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge8 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (-4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G031082E2AtanH0 = N3.frac (1276700998257654876845861215083571952241831538706053495579138353812291677125664469404831495803581407833201334150296970024459) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9422697e5498687
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G031082E2AtanH1 = N3.frac (351687404248651608386794453265988821185288714161952339726886770823232617318398576241216453472935501) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4619d1b731e02b3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4301238477950621081161 : Int) * (351687404248651608386794453265988821185288714161952339726886770823232617318398576241216453472935501 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1512691395364875033818775057918925551372828744412143272038027675328895772671921936842954070086818727570735976213039196661 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH1) = N3.frac (-1512691395364875033818775057918925551372828744412143272038027675328895772671921936842954070086818727570735976213039196661) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1512691395364875033818775057918925551372828744412143272038027675328895772671921936842954070086818727570735976213039196661 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276700998257654876845861215083571952241831538706053495579138353812291677125664469404831495803581407833201334150296970024459 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH1)) = N3.frac (1276700998257654876845861215083571952241831538706053495579138353812291677125664469404831495803581407833201334150296970024459) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276700998257654876845861215083571952241831538706053495579138353812291677125664469404831495803581407833201334150296970024459 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276700998257654876845861215083571952241831538706053495579138353812291677125664469404831495803581407833201334150296970024459 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G031082E2AtanDown ^ 2)) * q11EdgeS001G031082E2AtanH1)) = q11EdgeS001G031082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G031082E2AtanDown ^ 2) 0 5 q11EdgeS001G031082E2AtanH1 q11EdgeS001G031082E2AtanH0 q11EdgeS001G031082E2AtanH1_exact hBridge33
theorem q11EdgeS001G031082E2AtanP0_exact : (q11EdgeS001G031082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G031082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G031082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G031082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7f098046823c5c2c : q11EdgeS001G031082E2AtanP1 = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanP1_exact : (q11EdgeS001G031082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G031082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G031082E2AtanP1 = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f098046823c5c2c
  have hBridge2 : q11EdgeS001G031082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge10 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4301238477950621081161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E2AtanP0 * (q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4301238477950621081161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4301238477950621081161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E2AtanP0 * (q11EdgeS001G031082E2AtanDown ^ 2)) = q11EdgeS001G031082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2AtanDown ^ 2) 0 q11EdgeS001G031082E2AtanP0 q11EdgeS001G031082E2AtanP1 q11EdgeS001G031082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63d3ae7ed4312887 : q11EdgeS001G031082E2AtanP2 = N3.frac (18500652444202975472577746503541708549107921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanP2_exact : (q11EdgeS001G031082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G031082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G031082E2AtanP2 = N3.frac (18500652444202975472577746503541708549107921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63d3ae7ed4312887
  have hBridge2 : q11EdgeS001G031082E2AtanP1 = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f098046823c5c2c
  have hBridge3 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge10 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4301238477950621081161 : Int) * (4301238477950621081161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18500652444202975472577746503541708549107921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E2AtanP1 * (q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (18500652444202975472577746503541708549107921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18500652444202975472577746503541708549107921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18500652444202975472577746503541708549107921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E2AtanP1 * (q11EdgeS001G031082E2AtanDown ^ 2)) = q11EdgeS001G031082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2AtanDown ^ 2) 1 q11EdgeS001G031082E2AtanP1 q11EdgeS001G031082E2AtanP2 q11EdgeS001G031082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb9700331f5906ce : q11EdgeS001G031082E2AtanP3 = N3.frac (79575718160197043929230791405660835874568640327286445523088976281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanP3_exact : (q11EdgeS001G031082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G031082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G031082E2AtanP3 = N3.frac (79575718160197043929230791405660835874568640327286445523088976281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb9700331f5906ce
  have hBridge2 : q11EdgeS001G031082E2AtanP2 = N3.frac (18500652444202975472577746503541708549107921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_63d3ae7ed4312887
  have hBridge3 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge10 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18500652444202975472577746503541708549107921 : Int) * (4301238477950621081161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (79575718160197043929230791405660835874568640327286445523088976281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E2AtanP2 * (q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (79575718160197043929230791405660835874568640327286445523088976281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79575718160197043929230791405660835874568640327286445523088976281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (79575718160197043929230791405660835874568640327286445523088976281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E2AtanP2 * (q11EdgeS001G031082E2AtanDown ^ 2)) = q11EdgeS001G031082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2AtanDown ^ 2) 2 q11EdgeS001G031082E2AtanP2 q11EdgeS001G031082E2AtanP3 q11EdgeS001G031082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f21e2525fb36919b : q11EdgeS001G031082E2AtanP4 = N3.frac (342274140861193530481676280703990889372817552288055748336905482406877134857644904942241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanP4_exact : (q11EdgeS001G031082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G031082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G031082E2AtanP4 = N3.frac (342274140861193530481676280703990889372817552288055748336905482406877134857644904942241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f21e2525fb36919b
  have hBridge2 : q11EdgeS001G031082E2AtanP3 = N3.frac (79575718160197043929230791405660835874568640327286445523088976281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb9700331f5906ce
  have hBridge3 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge10 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79575718160197043929230791405660835874568640327286445523088976281 : Int) * (4301238477950621081161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (342274140861193530481676280703990889372817552288055748336905482406877134857644904942241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E2AtanP3 * (q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (342274140861193530481676280703990889372817552288055748336905482406877134857644904942241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (342274140861193530481676280703990889372817552288055748336905482406877134857644904942241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (342274140861193530481676280703990889372817552288055748336905482406877134857644904942241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E2AtanP3 * (q11EdgeS001G031082E2AtanDown ^ 2)) = q11EdgeS001G031082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2AtanDown ^ 2) 3 q11EdgeS001G031082E2AtanP3 q11EdgeS001G031082E2AtanP4 q11EdgeS001G031082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7114575fd32de157 : q11EdgeS001G031082E2AtanP5 = N3.frac (1472202704679656543290178563597607975890250395265426539028595824831376519223913989180638851169373211678221801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanP5_exact : (q11EdgeS001G031082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G031082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G031082E2AtanP5 = N3.frac (1472202704679656543290178563597607975890250395265426539028595824831376519223913989180638851169373211678221801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7114575fd32de157
  have hBridge2 : q11EdgeS001G031082E2AtanP4 = N3.frac (342274140861193530481676280703990889372817552288055748336905482406877134857644904942241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f21e2525fb36919b
  have hBridge3 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge10 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (342274140861193530481676280703990889372817552288055748336905482406877134857644904942241 : Int) * (4301238477950621081161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1472202704679656543290178563597607975890250395265426539028595824831376519223913989180638851169373211678221801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E2AtanP4 * (q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (1472202704679656543290178563597607975890250395265426539028595824831376519223913989180638851169373211678221801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1472202704679656543290178563597607975890250395265426539028595824831376519223913989180638851169373211678221801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1472202704679656543290178563597607975890250395265426539028595824831376519223913989180638851169373211678221801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E2AtanP4 * (q11EdgeS001G031082E2AtanDown ^ 2)) = q11EdgeS001G031082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2AtanDown ^ 2) 4 q11EdgeS001G031082E2AtanP4 q11EdgeS001G031082E2AtanP5 q11EdgeS001G031082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_613e12a780e50dd4 : q11EdgeS001G031082E2AtanP6 = N3.frac (6332294920711113609955255711291280517341137421074337909712965937141454847057122746022831547131755863270743885017699196704580590961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanP6_exact : (q11EdgeS001G031082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G031082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G031082E2AtanP6 = N3.frac (6332294920711113609955255711291280517341137421074337909712965937141454847057122746022831547131755863270743885017699196704580590961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_613e12a780e50dd4
  have hBridge2 : q11EdgeS001G031082E2AtanP5 = N3.frac (1472202704679656543290178563597607975890250395265426539028595824831376519223913989180638851169373211678221801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7114575fd32de157
  have hBridge3 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65583827869 : Int) * (65583827869 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4301238477950621081161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G031082E2AtanDown ^ 2) = (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanDown) := pow_two q11EdgeS001G031082E2AtanDown
  have hBridge10 : (q11EdgeS001G031082E2AtanDown ^ 2) = N3.frac (4301238477950621081161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1472202704679656543290178563597607975890250395265426539028595824831376519223913989180638851169373211678221801 : Int) * (4301238477950621081161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6332294920711113609955255711291280517341137421074337909712965937141454847057122746022831547131755863270743885017699196704580590961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G031082E2AtanP5 * (q11EdgeS001G031082E2AtanDown ^ 2)) = N3.frac (6332294920711113609955255711291280517341137421074337909712965937141454847057122746022831547131755863270743885017699196704580590961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6332294920711113609955255711291280517341137421074337909712965937141454847057122746022831547131755863270743885017699196704580590961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6332294920711113609955255711291280517341137421074337909712965937141454847057122746022831547131755863270743885017699196704580590961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G031082E2AtanP5 * (q11EdgeS001G031082E2AtanDown ^ 2)) = q11EdgeS001G031082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G031082E2AtanDown ^ 2) 5 q11EdgeS001G031082E2AtanP5 q11EdgeS001G031082E2AtanP6 q11EdgeS001G031082E2AtanP5_exact hBridge19
def q11EdgeS001G031082E2AtanSeries : QI := ⟨((1315918415047543584316541077075777290521544849612666465202968885763510522098478320766780756957891612528894536526678248834590053025597402538377675243268062372893 : Rat) / (6435 * 2 ^ 520)), ((1315918415067632447381003181788789158597872282384594852446499889769100215652524594662080056417124574012436753122408563611522940243190624003731561569490118843363 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G031082E2AtanShifted : QI := ⟨((641525394693471919876308071959712872384328813546509801474490541226566317454217904688776654897214968345914430954184212804268343803701615607517447060154157693998210657721116557 : Rat) / (613689422607421875 * 2 ^ 520)), ((641525394695387743155558891896079176933759275851008202410298705838574589993690450909094330472890634981327685490182249650258695383501019826841822815368871083719500661693487219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS001G031082E2AtanPositive : QI := ⟨((2667242173656111818269150912084692031199016840424981305859384483686085003461266928034992233484236129516769003938082478122631192539317850945601573181576120936778345014327371661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2667242173658027641558933866301964172215214740579022507067449694081236836960901964232159219549843836532519179996139111594254522025297679693398105459727220578648719555818559603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS001G031082E2AtanValue : QI := ⟨((1392245724281 : Rat) / 1099511627776), ((1392245724283 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_865605dbacf7f2de : q11EdgeS001G031082E2AtanSeries.lo = N3.frac (1315918415047543584316541077075777290521544849612666465202968885763510522098478320766780756957891612528894536526678248834590053025597402538377675243268062372893) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_088dfad723f8a382 : q11EdgeS001G031082E2AtanSeries.hi = N3.frac (1315918415067632447381003181788789158597872282384594852446499889769100215652524594662080056417124574012436753122408563611522940243190624003731561569490118843363) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanSeries_exact : atser q11EdgeS001G031082E2AtanRatio = q11EdgeS001G031082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G031082E2AtanRatio q11EdgeS001G031082E2AtanDown q11EdgeS001G031082E2AtanUp q11EdgeS001G031082E2AtanH0 q11EdgeS001G031082E2AtanP6 q11EdgeS001G031082E2AtanSeries
    q11EdgeS001G031082E2AtanDown_exact q11EdgeS001G031082E2AtanUp_exact q11EdgeS001G031082E2AtanH0_exact q11EdgeS001G031082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E2AtanDown = N3.frac (65583827869) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G031082E2AtanUp = N3.frac (32791913935) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G031082E2AtanH0 = N3.frac (1276700998257654876845861215083571952241831538706053495579138353812291677125664469404831495803581407833201334150296970024459) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9422697e5498687
  have hBridge7 : q11EdgeS001G031082E2AtanP6 = N3.frac (6332294920711113609955255711291280517341137421074337909712965937141454847057122746022831547131755863270743885017699196704580590961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_613e12a780e50dd4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65583827869 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65583827869 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G031082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (65583827869 : Int) * (1276700998257654876845861215083571952241831538706053495579138353812291677125664469404831495803581407833201334150296970024459 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (83730938509910506354667355575104169365504568295793223442367962263761357289030903243695685697731878885061364562134227857316371775847871 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanH0) = N3.frac (83730938509910506354667355575104169365504568295793223442367962263761357289030903243695685697731878885061364562134227857316371775847871) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65583827869 : Int) * (6332294920711113609955255711291280517341137421074337909712965937141454847057122746022831547131755863270743885017699196704580590961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (415296140095660678070608695361206501169894426176413950523756421218945448593630059385565988531072037200479966298585112135092785521424521292109 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanP6) = N3.frac (415296140095660678070608695361206501169894426176413950523756421218945448593630059385565988531072037200479966298585112135092785521424521292109) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (415296140095660678070608695361206501169894426176413950523756421218945448593630059385565988531072037200479966298585112135092785521424521292109 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (415296140095660678070608695361206501169894426176413950523756421218945448593630059385565988531072037200479966298585112135092785521424521292109 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanP6) / (13 : Rat)) = N3.frac (415296140095660678070608695361206501169894426176413950523756421218945448593630059385565988531072037200479966298585112135092785521424521292109) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((83730938509910506354667355575104169365504568295793223442367962263761357289030903243695685697731878885061364562134227857316371775847871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (415296140095660678070608695361206501169894426176413950523756421218945448593630059385565988531072037200479966298585112135092785521424521292109 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1315918415047543584316541077075777290521544849612666465202968885763510522098478320766780756957891612528894536526678248834590053025597402538377675243268062372893 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanH0) - ((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanP6) / (13 : Rat))) = N3.frac (1315918415047543584316541077075777290521544849612666465202968885763510522098478320766780756957891612528894536526678248834590053025597402538377675243268062372893) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((83730938509910506354667355575104169365504568295793223442367962263761357289030903243695685697731878885061364562134227857316371775847871 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (415296140095660678070608695361206501169894426176413950523756421218945448593630059385565988531072037200479966298585112135092785521424521292109 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1315918415047543995459719771779848580424153257207102623398450800413321540617335327522774864651650404239223182287995077309756688624858416280235341453544141560803 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanH0) + ((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanP6) / (13 : Rat))) = N3.frac (1315918415047543995459719771779848580424153257207102623398450800413321540617335327522774864651650404239223182287995077309756688624858416280235341453544141560803) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32791913935 : Int) * 1099511627776 - (65583827869 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G031082E2AtanUp - q11EdgeS001G031082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1315918415047543995459719771779848580424153257207102623398450800413321540617335327522774864651650404239223182287995077309756688624858416280235341453544141560803 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1315918415067632447381003181788789158597872282384594852446499889769100215652524594662080056417124574012436753122408563611522940243190624003731561569490118843363 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanH0) + ((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G031082E2AtanUp - q11EdgeS001G031082E2AtanDown)) = N3.frac (1315918415067632447381003181788789158597872282384594852446499889769100215652524594662080056417124574012436753122408563611522940243190624003731561569490118843363) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G031082E2AtanSeries.lo = N3.frac (1315918415047543584316541077075777290521544849612666465202968885763510522098478320766780756957891612528894536526678248834590053025597402538377675243268062372893) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_865605dbacf7f2de
  have hBridge52 : q11EdgeS001G031082E2AtanSeries.hi = N3.frac (1315918415067632447381003181788789158597872282384594852446499889769100215652524594662080056417124574012436753122408563611522940243190624003731561569490118843363) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_088dfad723f8a382
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1315918415047543584316541077075777290521544849612666465202968885763510522098478320766780756957891612528894536526678248834590053025597402538377675243268062372893 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1315918415047543584316541077075777290521544849612666465202968885763510522098478320766780756957891612528894536526678248834590053025597402538377675243268062372893 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanH0) - ((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanP6) / (13 : Rat))) = q11EdgeS001G031082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1315918415067632447381003181788789158597872282384594852446499889769100215652524594662080056417124574012436753122408563611522940243190624003731561569490118843363 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1315918415067632447381003181788789158597872282384594852446499889769100215652524594662080056417124574012436753122408563611522940243190624003731561569490118843363 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanH0) + ((q11EdgeS001G031082E2AtanDown * q11EdgeS001G031082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G031082E2AtanUp - q11EdgeS001G031082E2AtanDown)) = q11EdgeS001G031082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1e5a405d9237bed5 : q11EdgeS001G031082E2AtanShifted.lo = N3.frac (641525394693471919876308071959712872384328813546509801474490541226566317454217904688776654897214968345914430954184212804268343803701615607517447060154157693998210657721116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7d377454b8ca9c9 : q11EdgeS001G031082E2AtanShifted.hi = N3.frac (641525394695387743155558891896079176933759275851008202410298705838574589993690450909094330472890634981327685490182249650258695383501019826841822815368871083719500661693487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanShifted_exact : atanS q11EdgeS001G031082E2AtanReduced = q11EdgeS001G031082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G031082E2AtanReduced q11EdgeS001G031082E2AtanRatio q11EdgeS001G031082E2AtanIndex q11EdgeS001G031082E2AtanSeries q11EdgeS001G031082E2AtanShifted
    q11EdgeS001G031082E2AtanIndex_exact q11EdgeS001G031082E2AtanRatio_exact q11EdgeS001G031082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G031082E2AtanSeries.lo = N3.frac (1315918415047543584316541077075777290521544849612666465202968885763510522098478320766780756957891612528894536526678248834590053025597402538377675243268062372893) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_865605dbacf7f2de
  have hBridge9 : q11EdgeS001G031082E2AtanSeries.hi = N3.frac (1315918415067632447381003181788789158597872282384594852446499889769100215652524594662080056417124574012436753122408563611522940243190624003731561569490118843363) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_088dfad723f8a382
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1315918415047543584316541077075777290521544849612666465202968885763510522098478320766780756957891612528894536526678248834590053025597402538377675243268062372893 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (641525394693471919876308071959712872384328813546509801474490541226566317454217904688776654897214968345914430954184212804268343803701615607517447060154157693998210657721116557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G031082E2AtanSeries.lo) = N3.frac (641525394693471919876308071959712872384328813546509801474490541226566317454217904688776654897214968345914430954184212804268343803701615607517447060154157693998210657721116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1315918415067632447381003181788789158597872282384594852446499889769100215652524594662080056417124574012436753122408563611522940243190624003731561569490118843363 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (641525394695387743155558891896079176933759275851008202410298705838574589993690450909094330472890634981327685490182249650258695383501019826841822815368871083719500661693487219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G031082E2AtanSeries.hi) = N3.frac (641525394695387743155558891896079176933759275851008202410298705838574589993690450909094330472890634981327685490182249650258695383501019826841822815368871083719500661693487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G031082E2AtanShifted.lo = N3.frac (641525394693471919876308071959712872384328813546509801474490541226566317454217904688776654897214968345914430954184212804268343803701615607517447060154157693998210657721116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e5a405d9237bed5
  have hBridge21 : q11EdgeS001G031082E2AtanShifted.hi = N3.frac (641525394695387743155558891896079176933759275851008202410298705838574589993690450909094330472890634981327685490182249650258695383501019826841822815368871083719500661693487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7d377454b8ca9c9
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (641525394693471919876308071959712872384328813546509801474490541226566317454217904688776654897214968345914430954184212804268343803701615607517447060154157693998210657721116557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (641525394693471919876308071959712872384328813546509801474490541226566317454217904688776654897214968345914430954184212804268343803701615607517447060154157693998210657721116557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G031082E2AtanSeries.lo) = q11EdgeS001G031082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (641525394695387743155558891896079176933759275851008202410298705838574589993690450909094330472890634981327685490182249650258695383501019826841822815368871083719500661693487219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (641525394695387743155558891896079176933759275851008202410298705838574589993690450909094330472890634981327685490182249650258695383501019826841822815368871083719500661693487219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G031082E2AtanSeries.hi) = q11EdgeS001G031082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G031082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_68ab6f335e912ad3 : q11EdgeS001G031082E2AtanPositive.lo = N3.frac (2667242173656111818269150912084692031199016840424981305859384483686085003461266928034992233484236129516769003938082478122631192539317850945601573181576120936778345014327371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cce5934b5d802d75 : q11EdgeS001G031082E2AtanPositive.hi = N3.frac (2667242173658027641558933866301964172215214740579022507067449694081236836960901964232159219549843836532519179996139111594254522025297679693398105459727220578648719555818559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G031082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G031082E2AtanPositive_exact : atanP q11EdgeS001G031082E2AtanMagnitude = q11EdgeS001G031082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G031082E2AtanMagnitude q11EdgeS001G031082E2AtanReduced q11EdgeS001G031082E2AtanShifted q11EdgeS001G031082E2AtanPositive
    q11EdgeS001G031082E2AtanReduced_exact q11EdgeS001G031082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E2AtanMagnitude = N3.frac (79984098066843240409) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (1 : Int) * 25141843590000000000 < (79984098066843240409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54842254476843240408 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G031082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G031082E2AtanShifted.lo = N3.frac (641525394693471919876308071959712872384328813546509801474490541226566317454217904688776654897214968345914430954184212804268343803701615607517447060154157693998210657721116557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e5a405d9237bed5
  have hBridge24 : q11EdgeS001G031082E2AtanShifted.hi = N3.frac (641525394695387743155558891896079176933759275851008202410298705838574589993690450909094330472890634981327685490182249650258695383501019826841822815368871083719500661693487219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7d377454b8ca9c9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (641525394695387743155558891896079176933759275851008202410298705838574589993690450909094330472890634981327685490182249650258695383501019826841822815368871083719500661693487219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2667242173656111818269150912084692031199016840424981305859384483686085003461266928034992233484236129516769003938082478122631192539317850945601573181576120936778345014327371661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082E2AtanShifted.hi) = N3.frac (2667242173656111818269150912084692031199016840424981305859384483686085003461266928034992233484236129516769003938082478122631192539317850945601573181576120936778345014327371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (641525394693471919876308071959712872384328813546509801474490541226566317454217904688776654897214968345914430954184212804268343803701615607517447060154157693998210657721116557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2667242173658027641558933866301964172215214740579022507067449694081236836960901964232159219549843836532519179996139111594254522025297679693398105459727220578648719555818559603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082E2AtanShifted.lo) = N3.frac (2667242173658027641558933866301964172215214740579022507067449694081236836960901964232159219549843836532519179996139111594254522025297679693398105459727220578648719555818559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G031082E2AtanPositive.lo = N3.frac (2667242173656111818269150912084692031199016840424981305859384483686085003461266928034992233484236129516769003938082478122631192539317850945601573181576120936778345014327371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68ab6f335e912ad3
  have hBridge46 : q11EdgeS001G031082E2AtanPositive.hi = N3.frac (2667242173658027641558933866301964172215214740579022507067449694081236836960901964232159219549843836532519179996139111594254522025297679693398105459727220578648719555818559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cce5934b5d802d75
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2667242173656111818269150912084692031199016840424981305859384483686085003461266928034992233484236129516769003938082478122631192539317850945601573181576120936778345014327371661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2667242173656111818269150912084692031199016840424981305859384483686085003461266928034992233484236129516769003938082478122631192539317850945601573181576120936778345014327371661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G031082E2AtanShifted.hi) = q11EdgeS001G031082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2667242173658027641558933866301964172215214740579022507067449694081236836960901964232159219549843836532519179996139111594254522025297679693398105459727220578648719555818559603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2667242173658027641558933866301964172215214740579022507067449694081236836960901964232159219549843836532519179996139111594254522025297679693398105459727220578648719555818559603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G031082E2AtanShifted.lo) = q11EdgeS001G031082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G031082E2AtanValue_exact : atanI q11EdgeS001G031082E2AtanArgument = q11EdgeS001G031082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G031082E2AtanArgument q11EdgeS001G031082E2AtanMagnitude q11EdgeS001G031082E2AtanPositive q11EdgeS001G031082E2AtanValue
    q11EdgeS001G031082E2AtanMagnitude_exact q11EdgeS001G031082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E2AtanArgument = N3.frac (79984098066843240409) (25141843590000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25141843590000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25141843589999999999 rfl
  have hInt7 : (0 : Int) * 25141843590000000000 ≤ (79984098066843240409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79984098066843240409 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G031082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G031082E2AtanPositive.lo = N3.frac (2667242173656111818269150912084692031199016840424981305859384483686085003461266928034992233484236129516769003938082478122631192539317850945601573181576120936778345014327371661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68ab6f335e912ad3
  have hBridge10 : q11EdgeS001G031082E2AtanPositive.hi = N3.frac (2667242173658027641558933866301964172215214740579022507067449694081236836960901964232159219549843836532519179996139111594254522025297679693398105459727220578648719555818559603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cce5934b5d802d75
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1392245724281 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2667242173656111818269150912084692031199016840424981305859384483686085003461266928034992233484236129516769003938082478122631192539317850945601573181576120936778345014327371661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 528890469230515106960990843799843834890857223241631169730397666223290652926156668904763365571060794336017055403038129503903871437867610624411412429316976010422456737842855936 rfl
  have hInt13 : (2667242173656111818269150912084692031199016840424981305859384483686085003461266928034992233484236129516769003938082478122631192539317850945601573181576120936778345014327371661 : Int) * 1099511627776 < ((1392245724281 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1577536386950652186392496726108716219560551933387081022302100329146571445060251407162620938840658530790578525833046776190527433149409639805405495074446479989577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS001G031082E2AtanPositive.lo) = N3.frac (1392245724281) 1099511627776 := root129_rdn_cert (1392245724281 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1392245724283 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2667242173658027641558933866301964172215214740579022507067449694081236836960901964232159219549843836532519179996139111594254522025297679693398105459727220578648719555818559603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 528933596929775154778479016987651761362410351463036118827208300708073906007502321521618932697712816561853621746126132075931443642075338592635671842819677316188161206206332927 rfl
  have hInt17 : (2667242173658027641558933866301964172215214740579022507067449694081236836960901964232159219549843836532519179996139111594254522025297679693398105459727220578648719555818559603 : Int) * 1099511627776 ≤ (1392245724283 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1577493259251392138575008552920908293088998805165676073205289694661788191978905754545765371714006508564741959489958773618499860945201911837181235660943778683811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS001G031082E2AtanPositive.hi) = N3.frac (1392245724283) 1099511627776 := root129_rup_cert (1392245724283 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G031082E2AtanValue.lo = N3.frac (1392245724281) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G031082E2AtanValue.hi = N3.frac (1392245724283) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1392245724281 : Int) * 1099511627776 = (1392245724281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G031082E2AtanPositive.lo) = q11EdgeS001G031082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1392245724283 : Int) * 1099511627776 = (1392245724283 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G031082E2AtanPositive.hi) = q11EdgeS001G031082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G031082E2 : EV := ⟨⟨((-646354507879 : Rat) / 1099511627776), ((-323177253861 : Rat) / 549755813888)⟩, ⟨((-1918397095741 : Rat) / 2199023255552), ((-1918397094959 : Rat) / 2199023255552)⟩, ⟨((1392245724281 : Rat) / 1099511627776), ((1392245724283 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G031082E2AtU_exact : edge q11EdgeS001G031082E2U q11EdgeS001G031082Y = q11EdgeS001G031082E2 := by
  refine q11Edge082_exact q11EdgeS001G031082E2U q11EdgeS001G031082Y q11EdgeS001G031082E2LogArgument q11EdgeS001G031082E2AtanArgument q11EdgeS001G031082E2LogValue q11EdgeS001G031082E2AtanValue q11EdgeS001G031082E2
    q11EdgeS001G031082E2LogArgument_exact q11EdgeS001G031082E2AtanArgument_exact q11EdgeS001G031082E2LogValue_exact q11EdgeS001G031082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G031082E2U = N3.frac (79984098066843240409) (200602689021094205000) := rfl
  have hBridge5 : q11EdgeS001G031082Y = N3.frac (5028368718000000) (40120537804218841) := rfl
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
  have hInt17 : 0 < (200602689021094205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200602689021094204999 rfl
  have hInt18 : (0 : Int) * 200602689021094205000 ≤ (79984098066843240409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79984098066843240409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G031082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40120537804218841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40120537804218840 rfl
  have hInt22 : (0 : Int) * 40120537804218841 ≤ (5028368718000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5028368718000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G031082E2LogValue.lo = N3.frac (-1918397095741) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G031082E2LogValue.hi = N3.frac (-1918397094959) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1918397095741 : Int) * (2199023255552 : Int) = (-1918397095741 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.lo) = N3.frac (-1918397095741) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1918397094959 : Int) * (2199023255552 : Int) = (-1918397094959 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.hi) = N3.frac (-1918397094959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G031082E2AtanValue.lo = N3.frac (1392245724281) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G031082E2AtanValue.hi = N3.frac (1392245724283) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1918397095741 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4117420351293 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4117420351293) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79984098066843240409 : Int) * (-4117420351293 : Int) * (441129978283652026680381276160000 : Int) = (-329328153160235457120387232998837 : Int) * 200602689021094205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.lo) - (1 : Rat))) = N3.frac (-329328153160235457120387232998837) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5028368718000000 : Int) * (1392245724281 : Int) * (344632795534103145844047872 : Int) = (54693162872998698763734375 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G031082Y * q11EdgeS001G031082E2AtanValue.lo) = N3.frac (54693162872998698763734375) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-329328153160235457120387232998837 : Int) * 344632795534103145844047872 + (54693162872998698763734375 : Int) * 441129978283652026680381276160000) * (441129978283652026680381276160000 : Int) = (-259320904682797122702807232998837 : Int) * 441129978283652026680381276160000 * 344632795534103145844047872 := rfl
  have hBridge57 : ((q11EdgeS001G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E2AtanValue.lo)) = N3.frac (-259320904682797122702807232998837) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1918397094959 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4117420350511 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4117420350511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200602689021094205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79984098066843240409 : Int) * (-4117420350511 : Int) * (441129978283652026680381276160000 : Int) = (-329328153097687892432115818998999 : Int) * 200602689021094205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.hi) - (1 : Rat))) = N3.frac (-329328153097687892432115818998999) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40120537804218841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5028368718000000 : Int) * (1392245724283 : Int) * (344632795534103145844047872 : Int) = (54693162873077267024953125 : Int) * 40120537804218841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G031082Y * q11EdgeS001G031082E2AtanValue.hi) = N3.frac (54693162873077267024953125) (344632795534103145844047872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344632795534103145844047872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441129978283652026680381276160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-329328153097687892432115818998999 : Int) * 344632795534103145844047872 + (54693162873077267024953125 : Int) * 441129978283652026680381276160000) * (441129978283652026680381276160000 : Int) = (-259320904620148990640175818998999 : Int) * 441129978283652026680381276160000 * 344632795534103145844047872 := rfl
  have hBridge77 : ((q11EdgeS001G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E2AtanValue.hi)) = N3.frac (-259320904620148990640175818998999) (441129978283652026680381276160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441129978283652026680381276160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-646354507879 : Int) * 441129978283652026680381276160000 ≤ (-259320904682797122702807232998837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76657448146032337185023079743488 rfl
  have hInt80 : (-259320904682797122702807232998837 : Int) * 1099511627776 < ((-646354507879 : Int)+1) * 441129978283652026680381276160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364472530137619689495358196416511 rfl
  have hBridge81 : (rdn ((q11EdgeS001G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E2AtanValue.lo))) = N3.frac (-646354507879) 1099511627776 := root129_rdn_cert (-646354507879 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441129978283652026680381276160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-646354507722 : Int)-1) * 441129978283652026680381276160000 < (-259320904620148990640175818998999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142730497205998563919978379083775 rfl
  have hInt84 : (-259320904620148990640175818998999 : Int) * 1099511627776 ≤ (-646354507722 : Int) * 441129978283652026680381276160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298399481077653462760402897076224 rfl
  have hBridge85 : (rup ((q11EdgeS001G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E2AtanValue.hi))) = N3.frac (-646354507722) 1099511627776 := root129_rup_cert (-646354507722 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G031082E2.g.lo = N3.frac (-646354507879) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-646354507879 : Int) * 1099511627776 = (-646354507879 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E2AtanValue.lo))) = q11EdgeS001G031082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G031082E2.g.hi = N3.frac (-323177253861) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-646354507722 : Int) * 549755813888 = (-323177253861 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G031082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G031082Y * q11EdgeS001G031082E2AtanValue.hi))) = q11EdgeS001G031082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G031082E2.l.lo = N3.frac (-1918397095741) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1918397095741 : Int) * 2199023255552 = (-1918397095741 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.lo) = q11EdgeS001G031082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G031082E2.l.hi = N3.frac (-1918397094959) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1918397094959 : Int) * 2199023255552 = (-1918397094959 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G031082E2LogValue.hi) = q11EdgeS001G031082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G031082E2.a.lo = N3.frac (1392245724281) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1392245724281 : Int) * 1099511627776 = (1392245724281 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G031082E2AtanValue.lo = q11EdgeS001G031082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G031082E2.a.hi = N3.frac (1392245724283) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1392245724283 : Int) * 1099511627776 = (1392245724283 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G031082E2AtanValue.hi = q11EdgeS001G031082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G031082E2_exact : edge (q11EdgeS001G031082X - 2) q11EdgeS001G031082Y = q11EdgeS001G031082E2 := by
  rw [q11EdgeS001G031082E2U_exact]
  exact q11EdgeS001G031082E2AtU_exact

end Li2Lean.P0.Q11Data
end
