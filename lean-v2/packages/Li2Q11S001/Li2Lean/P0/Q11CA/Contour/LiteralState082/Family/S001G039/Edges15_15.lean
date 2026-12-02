/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G039.Coordinates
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
def q11EdgeS001G039082E2U : Rat := ((1991928058283667305689 : Rat) / 5018636378809567805000)
def q11EdgeS001G039082E2LogArgument : Rat := ((4456432559954013725761331384240856571764721 : Rat) / 25186711102710811757916620610892518025000000)
def q11EdgeS001G039082E2AtanArgument : Rat := ((1991928058283667305689 : Rat) / 699038747550000000000)
theorem q11EdgeS001G039082E2U_exact : q11EdgeS001G039082X - 2 = q11EdgeS001G039082E2U := by
  have hBridge1 : q11EdgeS001G039082X = N3.frac (12029200815902802915689) (5018636378809567805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029200815902802915689 : Int) * 1 - (2 : Int) * 5018636378809567805000) * (5018636378809567805000 : Int) = (1991928058283667305689 : Int) * 5018636378809567805000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082X - (2 : Rat)) = N3.frac (1991928058283667305689) (5018636378809567805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G039082E2U = N3.frac (1991928058283667305689) (5018636378809567805000) := rfl
  have hInt9 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1991928058283667305689 : Int) * 5018636378809567805000 = (1991928058283667305689 : Int) * 5018636378809567805000 := rfl
  have hBridge12 : (q11EdgeS001G039082X - (2 : Rat)) = q11EdgeS001G039082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G039082E2LogArgument_exact : q11EdgeS001G039082E2U ^ 2 + q11EdgeS001G039082Y ^ 2 = q11EdgeS001G039082E2LogArgument := by
  have hBridge1 : q11EdgeS001G039082E2U = N3.frac (1991928058283667305689) (5018636378809567805000) := rfl
  have hInt2 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1991928058283667305689 : Int) * (1991928058283667305689 : Int) * (25186711102710811757916620610892518025000000 : Int) = (3967777389377741094758831384240856571764721 : Int) * 5018636378809567805000 * 5018636378809567805000 := rfl
  have hBridge6 : (q11EdgeS001G039082E2U * q11EdgeS001G039082E2U) = N3.frac (3967777389377741094758831384240856571764721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2U ^ 2) = (q11EdgeS001G039082E2U * q11EdgeS001G039082E2U) := pow_two q11EdgeS001G039082E2U
  have hBridge8 : (q11EdgeS001G039082E2U ^ 2) = N3.frac (3967777389377741094758831384240856571764721) (25186711102710811757916620610892518025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt10 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139807749510000000 : Int) * (139807749510000000 : Int) * (1007468444108432470316664824435700721 : Int) = (19546206823050905240100000000000000 : Int) * 1003727275761913561 * 1003727275761913561 := rfl
  have hBridge14 : (q11EdgeS001G039082Y * q11EdgeS001G039082Y) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G039082Y ^ 2) = (q11EdgeS001G039082Y * q11EdgeS001G039082Y) := pow_two q11EdgeS001G039082Y
  have hBridge16 : (q11EdgeS001G039082Y ^ 2) = N3.frac (19546206823050905240100000000000000) (1007468444108432470316664824435700721) := hBridge15.trans hBridge14
  have hInt17 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007468444108432470316664824435700721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3967777389377741094758831384240856571764721 : Int) * 1007468444108432470316664824435700721 + (19546206823050905240100000000000000 : Int) * 25186711102710811757916620610892518025000000) * (25186711102710811757916620610892518025000000 : Int) = (4456432559954013725761331384240856571764721 : Int) * 25186711102710811757916620610892518025000000 * 1007468444108432470316664824435700721 := rfl
  have hBridge21 : ((q11EdgeS001G039082E2U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = N3.frac (4456432559954013725761331384240856571764721) (25186711102710811757916620610892518025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G039082E2LogArgument = N3.frac (4456432559954013725761331384240856571764721) (25186711102710811757916620610892518025000000) := rfl
  have hInt23 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4456432559954013725761331384240856571764721 : Int) * 25186711102710811757916620610892518025000000 = (4456432559954013725761331384240856571764721 : Int) * 25186711102710811757916620610892518025000000 := rfl
  have hBridge26 : ((q11EdgeS001G039082E2U ^ 2) + (q11EdgeS001G039082Y ^ 2)) = q11EdgeS001G039082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G039082E2AtanArgument_exact : q11EdgeS001G039082E2U / q11EdgeS001G039082Y = q11EdgeS001G039082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G039082E2U = N3.frac (1991928058283667305689) (5018636378809567805000) := rfl
  have hBridge2 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
  have hInt3 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (139807749510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1991928058283667305689 : Int) * 1003727275761913561 * (699038747550000000000 : Int) = (1991928058283667305689 : Int) * 5018636378809567805000 * (139807749510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G039082E2U / q11EdgeS001G039082Y) = N3.frac (1991928058283667305689) (699038747550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G039082E2AtanArgument = N3.frac (1991928058283667305689) (699038747550000000000) := rfl
  have hInt10 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1991928058283667305689 : Int) * 699038747550000000000 = (1991928058283667305689 : Int) * 699038747550000000000 := rfl
  have hBridge13 : (q11EdgeS001G039082E2U / q11EdgeS001G039082Y) = q11EdgeS001G039082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G039082E2LogK : Int := -2
def q11EdgeS001G039082E2LogDown : Rat := ((778172171521 : Rat) / 1099511627776)
def q11EdgeS001G039082E2LogUp : Rat := ((389086085761 : Rat) / 549755813888)
def q11EdgeS001G039082E2LogY : Rat := ((-321339456255 : Rat) / 1877683799297)
theorem q11EdgeS001G039082E2LogK_exact : logRed q11EdgeS001G039082E2LogArgument = q11EdgeS001G039082E2LogK := by
  have hBridge1 : q11EdgeS001G039082E2LogArgument = N3.frac (4456432559954013725761331384240856571764721) (25186711102710811757916620610892518025000000) := rfl
  have hInt2 : (25186711102710811757916620610892518025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8590970102346140911076918459793990971225681 : Int) * 4456432559954013725761331384240856571764721 + (-1520050741423172024111109131401107953698741 : Int) * 25186711102710811757916620610892518025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G039082E2LogArgument.num = (4456432559954013725761331384240856571764721 : Int) ∧ q11EdgeS001G039082E2LogArgument.den = (25186711102710811757916620610892518025000000 : Nat) := N3.canonical hInt2 (8590970102346140911076918459793990971225681) (-1520050741423172024111109131401107953698741) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4456432559954013725761331384240856571764721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4456432559954013725761331384240856571764721 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4456432559954013725761331384240856571764721 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25186711102710811757916620610892518025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25186711102710811757916620610892518025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25186711102710811757916620610892518025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3148338887838851469739577576361564753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4456432559954013725761331384240856571764721 : Int) * 8 * (3148338887838851469739577576361564753125000 : Int) = (4456432559954013725761331384240856571764721 : Int) * 25186711102710811757916620610892518025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G039082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4456432559954013725761331384240856571764721) (3148338887838851469739577576361564753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (3148338887838851469739577576361564753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3148338887838851469739577576361564753124999 rfl
  have hInt42 : (4 : Int) * 3148338887838851469739577576361564753125000 < (4456432559954013725761331384240856571764721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775942128506635298325683847276310702794162 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G039082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G039082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G039082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4456432559954013725761331384240856571764721 : Int) - (Nat.log2 25186711102710811757916620610892518025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G039082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G039082E2LogDown_exact : rdn (q11EdgeS001G039082E2LogArgument / pow2z q11EdgeS001G039082E2LogK) = q11EdgeS001G039082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G039082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G039082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G039082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G039082E2LogArgument = N3.frac (4456432559954013725761331384240856571764721) (25186711102710811757916620610892518025000000) := rfl
  have hInt11 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4456432559954013725761331384240856571764721 : Int) * 4 * (6296677775677702939479155152723129506250000 : Int) = (4456432559954013725761331384240856571764721 : Int) * 25186711102710811757916620610892518025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082E2LogArgument / pow2z q11EdgeS001G039082E2LogK) = N3.frac (4456432559954013725761331384240856571764721) (6296677775677702939479155152723129506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6296677775677702939479155152723129506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (778172171521 : Int) * 6296677775677702939479155152723129506250000 ≤ (4456432559954013725761331384240856571764721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1866129480828929254585438904104306094240496 rfl
  have hInt19 : (4456432559954013725761331384240856571764721 : Int) * 1099511627776 < ((778172171521 : Int)+1) * 6296677775677702939479155152723129506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4430548294848773684893716248618823412009503 rfl
  have hBridge20 : (rdn (q11EdgeS001G039082E2LogArgument / pow2z q11EdgeS001G039082E2LogK)) = N3.frac (778172171521) 1099511627776 := root129_rdn_cert (778172171521 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G039082E2LogDown = N3.frac (778172171521) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (778172171521 : Int) * 1099511627776 = (778172171521 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G039082E2LogArgument / pow2z q11EdgeS001G039082E2LogK)) = q11EdgeS001G039082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G039082E2LogUp_exact : rup (q11EdgeS001G039082E2LogArgument / pow2z q11EdgeS001G039082E2LogK) = q11EdgeS001G039082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G039082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G039082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G039082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G039082E2LogArgument = N3.frac (4456432559954013725761331384240856571764721) (25186711102710811757916620610892518025000000) := rfl
  have hInt18 : (25186711102710811757916620610892518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6296677775677702939479155152723129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4456432559954013725761331384240856571764721 : Int) * 4 * (6296677775677702939479155152723129506250000 : Int) = (4456432559954013725761331384240856571764721 : Int) * 25186711102710811757916620610892518025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G039082E2LogArgument / pow2z q11EdgeS001G039082E2LogK) = N3.frac (4456432559954013725761331384240856571764721) (6296677775677702939479155152723129506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6296677775677702939479155152723129506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((778172171522 : Int)-1) * 6296677775677702939479155152723129506250000 < (4456432559954013725761331384240856571764721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1866129480828929254585438904104306094240495 rfl
  have hInt26 : (4456432559954013725761331384240856571764721 : Int) * 1099511627776 ≤ (778172171522 : Int) * 6296677775677702939479155152723129506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4430548294848773684893716248618823412009504 rfl
  have hBridge27 : (rup (q11EdgeS001G039082E2LogArgument / pow2z q11EdgeS001G039082E2LogK)) = N3.frac (778172171522) 1099511627776 := root129_rup_cert (778172171522 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G039082E2LogUp = N3.frac (389086085761) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (778172171522 : Int) * 549755813888 = (389086085761 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G039082E2LogArgument / pow2z q11EdgeS001G039082E2LogK)) = q11EdgeS001G039082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G039082E2LogY_exact : logCoordinate q11EdgeS001G039082E2LogDown = q11EdgeS001G039082E2LogY := by
  have hBridge1 : q11EdgeS001G039082E2LogDown = N3.frac (778172171521) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((778172171521 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321339456255 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G039082E2LogDown - (1 : Rat)) = N3.frac (-321339456255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((778172171521 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1877683799297 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G039082E2LogDown + (1 : Rat)) = N3.frac (1877683799297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-321339456255 : Int) * 1099511627776 * (1877683799297 : Int) = (-321339456255 : Int) * 1099511627776 * (1877683799297 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G039082E2LogDown - (1 : Rat)) / (q11EdgeS001G039082E2LogDown + (1 : Rat))) = N3.frac (-321339456255) (1877683799297) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G039082E2LogDown = ((q11EdgeS001G039082E2LogDown - (1 : Rat)) / (q11EdgeS001G039082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G039082E2LogDown = N3.frac (-321339456255) (1877683799297) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt23 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-321339456255 : Int) * 1877683799297 = (-321339456255 : Int) * 1877683799297 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G039082E2LogDown = q11EdgeS001G039082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G039082E2LogH0 : Rat := ((42365264341278624444452359805744162166125202704760827918688295435277333640860356404575483818000640903441844173318891060014748 : Rat) / 41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773)
def q11EdgeS001G039082E2LogH1 : Rat := ((12111454454022140101244119709084995415724680141798811867550902090570986166479617489329335456427092717 : Rat) / 35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791)
def q11EdgeS001G039082E2LogH2 : Rat := ((3446867440924742107857254282993639909945482725766481459337058531902530266208 : Rat) / 16873123474733688591095921957644811450098916701976923213643917626826348961665)
def q11EdgeS001G039082E2LogH3 : Rat := ((139925263062526654315882864026723041199359823188791 : Rat) / 957151230308106506350795517039503761473507634447437)
def q11EdgeS001G039082E2LogH4 : Rat := ((39711992366882913882261524 : Rat) / 349043948564099241191726691)
def q11EdgeS001G039082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082E2LogP1 : Rat := ((103259046146259058625025 : Rat) / 3525696450142416577694209)
def q11EdgeS001G039082E2LogP2 : Rat := ((10662430611035257746348018682178499843556250625 : Rat) / 12430535458546837744815526195318230668487112135681)
def q11EdgeS001G039082E2LogP3 : Rat := ((1100992414496174851076673288542305221089766838674705201143156796890625 : Rat) / 43826294739568022314534862227648860909347835589550449905568617212535971329)
def q11EdgeS001G039082E2LogP4 : Rat := ((113687426535141699868873218820797375020705881080211315477112349764897958447771718507812890625 : Rat) / 154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761)
def q11EdgeS001G039082E2LogP5 : Rat := ((11739255222841633385809686359851843370642497999802121898740078836324037769527191759396882859252241133415283212890625 : Rat) / 544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049)
def q11EdgeS001G039082E2LogP6 : Rat := ((1212184296778116890352183528923981249027047598536590310993378990240826844155853413735283538433622457346036948049204499777233659668212890625 : Rat) / 1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241)
theorem q11EdgeS001G039082E2LogH6_exact : hsum (q11EdgeS001G039082E2LogY ^ 2) 6 0 = q11EdgeS001G039082E2LogH6 := by
  have hBridge1 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt2 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge6 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge8 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G039082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G039082E2LogH5_exact : hsum (q11EdgeS001G039082E2LogY ^ 2) 5 1 = q11EdgeS001G039082E2LogH5 := by
  have hBridge1 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt2 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge6 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge8 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103259046146259058625025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3525696450142416577694209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH6)) = q11EdgeS001G039082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 5 0 q11EdgeS001G039082E2LogH6 q11EdgeS001G039082E2LogH5 q11EdgeS001G039082E2LogH6_exact hBridge32
theorem q11EdgeS001G039082E2LogH4_exact : hsum (q11EdgeS001G039082E2LogY ^ 2) 4 2 = q11EdgeS001G039082E2LogH4 := by
  have hBridge1 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt2 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge6 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge8 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E2LogH4 = N3.frac (39711992366882913882261524) (349043948564099241191726691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38782660951566582354636299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103259046146259058625025 : Int) * (1 : Int) * (38782660951566582354636299 : Int) = (103259046146259058625025 : Int) * 3525696450142416577694209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH5) = N3.frac (103259046146259058625025) (38782660951566582354636299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38782660951566582354636299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349043948564099241191726691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38782660951566582354636299 + (103259046146259058625025 : Int) * 9) * (349043948564099241191726691 : Int) = (39711992366882913882261524 : Int) * 9 * 38782660951566582354636299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH5)) = N3.frac (39711992366882913882261524) (349043948564099241191726691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349043948564099241191726691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349043948564099241191726691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39711992366882913882261524 : Int) * 349043948564099241191726691 = (39711992366882913882261524 : Int) * 349043948564099241191726691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH5)) = q11EdgeS001G039082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 4 1 q11EdgeS001G039082E2LogH5 q11EdgeS001G039082E2LogH4 q11EdgeS001G039082E2LogH5_exact hBridge32
theorem q11EdgeS001G039082E2LogH3_exact : hsum (q11EdgeS001G039082E2LogY ^ 2) 3 3 = q11EdgeS001G039082E2LogH3 := by
  have hBridge1 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt2 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge6 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge8 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E2LogH3 = N3.frac (139925263062526654315882864026723041199359823188791) (957151230308106506350795517039503761473507634447437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E2LogH4 = N3.frac (39711992366882913882261524) (349043948564099241191726691) := rfl
  have hInt19 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349043948564099241191726691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136735890044015215192970788148500537353358233492491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103259046146259058625025 : Int) * (39711992366882913882261524 : Int) * (136735890044015215192970788148500537353358233492491 : Int) = (455624716930205588987439411174643406571655670900 : Int) * 3525696450142416577694209 * 349043948564099241191726691 := rfl
  have hBridge23 : ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH4) = N3.frac (455624716930205588987439411174643406571655670900) (136735890044015215192970788148500537353358233492491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136735890044015215192970788148500537353358233492491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (957151230308106506350795517039503761473507634447437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 136735890044015215192970788148500537353358233492491 + (455624716930205588987439411174643406571655670900 : Int) * 7) * (957151230308106506350795517039503761473507634447437 : Int) = (139925263062526654315882864026723041199359823188791 : Int) * 7 * 136735890044015215192970788148500537353358233492491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH4)) = N3.frac (139925263062526654315882864026723041199359823188791) (957151230308106506350795517039503761473507634447437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (957151230308106506350795517039503761473507634447437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (957151230308106506350795517039503761473507634447437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (139925263062526654315882864026723041199359823188791 : Int) * 957151230308106506350795517039503761473507634447437 = (139925263062526654315882864026723041199359823188791 : Int) * 957151230308106506350795517039503761473507634447437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH4)) = q11EdgeS001G039082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 3 2 q11EdgeS001G039082E2LogH4 q11EdgeS001G039082E2LogH3 q11EdgeS001G039082E2LogH4_exact hBridge32
theorem q11EdgeS001G039082E2LogH2_exact : hsum (q11EdgeS001G039082E2LogY ^ 2) 2 4 = q11EdgeS001G039082E2LogH2 := by
  have hBridge1 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt2 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge6 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge8 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E2LogH2 = N3.frac (3446867440924742107857254282993639909945482725766481459337058531902530266208) (16873123474733688591095921957644811450098916701976923213643917626826348961665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E2LogH3 = N3.frac (139925263062526654315882864026723041199359823188791) (957151230308106506350795517039503761473507634447437) := rfl
  have hInt19 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (957151230308106506350795517039503761473507634447437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3374624694946737718219184391528962290019783340395384642728783525365269792333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103259046146259058625025 : Int) * (139925263062526654315882864026723041199359823188791 : Int) * (3374624694946737718219184391528962290019783340395384642728783525365269792333 : Int) = (14448549195600877927613978292935523985139877074219363321655001307452094775 : Int) * 3525696450142416577694209 * 957151230308106506350795517039503761473507634447437 := rfl
  have hBridge23 : ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH3) = N3.frac (14448549195600877927613978292935523985139877074219363321655001307452094775) (3374624694946737718219184391528962290019783340395384642728783525365269792333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3374624694946737718219184391528962290019783340395384642728783525365269792333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16873123474733688591095921957644811450098916701976923213643917626826348961665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3374624694946737718219184391528962290019783340395384642728783525365269792333 + (14448549195600877927613978292935523985139877074219363321655001307452094775 : Int) * 5) * (16873123474733688591095921957644811450098916701976923213643917626826348961665 : Int) = (3446867440924742107857254282993639909945482725766481459337058531902530266208 : Int) * 5 * 3374624694946737718219184391528962290019783340395384642728783525365269792333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH3)) = N3.frac (3446867440924742107857254282993639909945482725766481459337058531902530266208) (16873123474733688591095921957644811450098916701976923213643917626826348961665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16873123474733688591095921957644811450098916701976923213643917626826348961665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16873123474733688591095921957644811450098916701976923213643917626826348961665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3446867440924742107857254282993639909945482725766481459337058531902530266208 : Int) * 16873123474733688591095921957644811450098916701976923213643917626826348961665 = (3446867440924742107857254282993639909945482725766481459337058531902530266208 : Int) * 16873123474733688591095921957644811450098916701976923213643917626826348961665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH3)) = q11EdgeS001G039082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 2 3 q11EdgeS001G039082E2LogH3 q11EdgeS001G039082E2LogH2 q11EdgeS001G039082E2LogH3_exact hBridge32
theorem q11EdgeS001G039082E2LogH1_exact : hsum (q11EdgeS001G039082E2LogY ^ 2) 1 5 = q11EdgeS001G039082E2LogH1 := by
  have hBridge1 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt2 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge6 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge8 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E2LogH1 = N3.frac (12111454454022140101244119709084995415724680141798811867550902090570986166479617489329335456427092717) (35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E2LogH2 = N3.frac (3446867440924742107857254282993639909945482725766481459337058531902530266208) (16873123474733688591095921957644811450098916701976923213643917626826348961665) := rfl
  have hInt19 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16873123474733688591095921957644811450098916701976923213643917626826348961665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11897902307536648612263157149108919039507224935966777419266470668567157526621315798715865281406699597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103259046146259058625025 : Int) * (3446867440924742107857254282993639909945482725766481459337058531902530266208 : Int) * (11897902307536648612263157149108919039507224935966777419266470668567157526621315798715865281406699597 : Int) = (71184048828497162993654186658692125405818401944011482761477140667942879952767230204490058340131040 : Int) * 3525696450142416577694209 * 16873123474733688591095921957644811450098916701976923213643917626826348961665 := rfl
  have hBridge23 : ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH2) = N3.frac (71184048828497162993654186658692125405818401944011482761477140667942879952767230204490058340131040) (11897902307536648612263157149108919039507224935966777419266470668567157526621315798715865281406699597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11897902307536648612263157149108919039507224935966777419266470668567157526621315798715865281406699597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11897902307536648612263157149108919039507224935966777419266470668567157526621315798715865281406699597 + (71184048828497162993654186658692125405818401944011482761477140667942879952767230204490058340131040 : Int) * 3) * (35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791 : Int) = (12111454454022140101244119709084995415724680141798811867550902090570986166479617489329335456427092717 : Int) * 3 * 11897902307536648612263157149108919039507224935966777419266470668567157526621315798715865281406699597 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH2)) = N3.frac (12111454454022140101244119709084995415724680141798811867550902090570986166479617489329335456427092717) (35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12111454454022140101244119709084995415724680141798811867550902090570986166479617489329335456427092717 : Int) * 35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791 = (12111454454022140101244119709084995415724680141798811867550902090570986166479617489329335456427092717 : Int) * 35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH2)) = q11EdgeS001G039082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 1 4 q11EdgeS001G039082E2LogH2 q11EdgeS001G039082E2LogH1 q11EdgeS001G039082E2LogH2_exact hBridge32
theorem q11EdgeS001G039082E2LogH0_exact : hsum (q11EdgeS001G039082E2LogY ^ 2) 0 6 = q11EdgeS001G039082E2LogH0 := by
  have hBridge1 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt2 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge6 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge8 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G039082E2LogH0 = N3.frac (42365264341278624444452359805744162166125202704760827918688295435277333640860356404575483818000640903441844173318891060014748) (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G039082E2LogH1 = N3.frac (12111454454022140101244119709084995415724680141798811867550902090570986166479617489329335456427092717) (35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791) := rfl
  have hInt19 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (103259046146259058625025 : Int) * (12111454454022140101244119709084995415724680141798811867550902090570986166479617489329335456427092717 : Int) * (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 : Int) = (416872411455395658919318518915697284337405087568783133993634453735594573721009392797511005979397579800687500706808070480975 : Int) * 3525696450142416577694209 * 35693706922609945836789471447326757118521674807900332257799412005701472579863947396147595844220098791 := rfl
  have hBridge23 : ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH1) = N3.frac (416872411455395658919318518915697284337405087568783133993634453735594573721009392797511005979397579800687500706808070480975) (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 + (416872411455395658919318518915697284337405087568783133993634453735594573721009392797511005979397579800687500706808070480975 : Int) * 1) * (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 : Int) = (42365264341278624444452359805744162166125202704760827918688295435277333640860356404575483818000640903441844173318891060014748 : Int) * 1 * 41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH1)) = N3.frac (42365264341278624444452359805744162166125202704760827918688295435277333640860356404575483818000640903441844173318891060014748) (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42365264341278624444452359805744162166125202704760827918688295435277333640860356404575483818000640903441844173318891060014748 : Int) * 41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 = (42365264341278624444452359805744162166125202704760827918688295435277333640860356404575483818000640903441844173318891060014748 : Int) * 41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G039082E2LogY ^ 2) * q11EdgeS001G039082E2LogH1)) = q11EdgeS001G039082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 0 5 q11EdgeS001G039082E2LogH1 q11EdgeS001G039082E2LogH0 q11EdgeS001G039082E2LogH1_exact hBridge32
theorem q11EdgeS001G039082E2LogP0_exact : (q11EdgeS001G039082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G039082E2LogP0 := by
  have hBridge1 : q11EdgeS001G039082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G039082E2LogP1_exact : (q11EdgeS001G039082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G039082E2LogP1 := by
  have hBridge1 : q11EdgeS001G039082E2LogP1 = N3.frac (103259046146259058625025) (3525696450142416577694209) := rfl
  have hBridge2 : q11EdgeS001G039082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt4 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge8 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge10 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (103259046146259058625025 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1 * 3525696450142416577694209 := rfl
  have hBridge15 : (q11EdgeS001G039082E2LogP0 * (q11EdgeS001G039082E2LogY ^ 2)) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103259046146259058625025 : Int) * 3525696450142416577694209 = (103259046146259058625025 : Int) * 3525696450142416577694209 := rfl
  have hBridge19 : (q11EdgeS001G039082E2LogP0 * (q11EdgeS001G039082E2LogY ^ 2)) = q11EdgeS001G039082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 0 q11EdgeS001G039082E2LogP0 q11EdgeS001G039082E2LogP1 q11EdgeS001G039082E2LogP0_exact hBridge19
theorem q11EdgeS001G039082E2LogP2_exact : (q11EdgeS001G039082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G039082E2LogP2 := by
  have hBridge1 : q11EdgeS001G039082E2LogP2 = N3.frac (10662430611035257746348018682178499843556250625) (12430535458546837744815526195318230668487112135681) := rfl
  have hBridge2 : q11EdgeS001G039082E2LogP1 = N3.frac (103259046146259058625025) (3525696450142416577694209) := rfl
  have hBridge3 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt4 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge8 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge10 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge9.trans hBridge8
  have hInt11 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12430535458546837744815526195318230668487112135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103259046146259058625025 : Int) * (103259046146259058625025 : Int) * (12430535458546837744815526195318230668487112135681 : Int) = (10662430611035257746348018682178499843556250625 : Int) * 3525696450142416577694209 * 3525696450142416577694209 := rfl
  have hBridge15 : (q11EdgeS001G039082E2LogP1 * (q11EdgeS001G039082E2LogY ^ 2)) = N3.frac (10662430611035257746348018682178499843556250625) (12430535458546837744815526195318230668487112135681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12430535458546837744815526195318230668487112135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12430535458546837744815526195318230668487112135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10662430611035257746348018682178499843556250625 : Int) * 12430535458546837744815526195318230668487112135681 = (10662430611035257746348018682178499843556250625 : Int) * 12430535458546837744815526195318230668487112135681 := rfl
  have hBridge19 : (q11EdgeS001G039082E2LogP1 * (q11EdgeS001G039082E2LogY ^ 2)) = q11EdgeS001G039082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 1 q11EdgeS001G039082E2LogP1 q11EdgeS001G039082E2LogP2 q11EdgeS001G039082E2LogP1_exact hBridge19
theorem q11EdgeS001G039082E2LogP3_exact : (q11EdgeS001G039082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G039082E2LogP3 := by
  have hBridge1 : q11EdgeS001G039082E2LogP3 = N3.frac (1100992414496174851076673288542305221089766838674705201143156796890625) (43826294739568022314534862227648860909347835589550449905568617212535971329) := rfl
  have hBridge2 : q11EdgeS001G039082E2LogP2 = N3.frac (10662430611035257746348018682178499843556250625) (12430535458546837744815526195318230668487112135681) := rfl
  have hBridge3 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt4 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge8 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge10 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge9.trans hBridge8
  have hInt11 : (12430535458546837744815526195318230668487112135681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43826294739568022314534862227648860909347835589550449905568617212535971329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10662430611035257746348018682178499843556250625 : Int) * (103259046146259058625025 : Int) * (43826294739568022314534862227648860909347835589550449905568617212535971329 : Int) = (1100992414496174851076673288542305221089766838674705201143156796890625 : Int) * 12430535458546837744815526195318230668487112135681 * 3525696450142416577694209 := rfl
  have hBridge15 : (q11EdgeS001G039082E2LogP2 * (q11EdgeS001G039082E2LogY ^ 2)) = N3.frac (1100992414496174851076673288542305221089766838674705201143156796890625) (43826294739568022314534862227648860909347835589550449905568617212535971329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43826294739568022314534862227648860909347835589550449905568617212535971329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43826294739568022314534862227648860909347835589550449905568617212535971329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1100992414496174851076673288542305221089766838674705201143156796890625 : Int) * 43826294739568022314534862227648860909347835589550449905568617212535971329 = (1100992414496174851076673288542305221089766838674705201143156796890625 : Int) * 43826294739568022314534862227648860909347835589550449905568617212535971329 := rfl
  have hBridge19 : (q11EdgeS001G039082E2LogP2 * (q11EdgeS001G039082E2LogY ^ 2)) = q11EdgeS001G039082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 2 q11EdgeS001G039082E2LogP2 q11EdgeS001G039082E2LogP3 q11EdgeS001G039082E2LogP2_exact hBridge19
theorem q11EdgeS001G039082E2LogP4_exact : (q11EdgeS001G039082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G039082E2LogP4 := by
  have hBridge1 : q11EdgeS001G039082E2LogP4 = N3.frac (113687426535141699868873218820797375020705881080211315477112349764897958447771718507812890625) (154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761) := rfl
  have hBridge2 : q11EdgeS001G039082E2LogP3 = N3.frac (1100992414496174851076673288542305221089766838674705201143156796890625) (43826294739568022314534862227648860909347835589550449905568617212535971329) := rfl
  have hBridge3 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt4 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge8 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge10 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge9.trans hBridge8
  have hInt11 : (43826294739568022314534862227648860909347835589550449905568617212535971329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1100992414496174851076673288542305221089766838674705201143156796890625 : Int) * (103259046146259058625025 : Int) * (154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761 : Int) = (113687426535141699868873218820797375020705881080211315477112349764897958447771718507812890625 : Int) * 43826294739568022314534862227648860909347835589550449905568617212535971329 * 3525696450142416577694209 := rfl
  have hBridge15 : (q11EdgeS001G039082E2LogP3 * (q11EdgeS001G039082E2LogY ^ 2)) = N3.frac (113687426535141699868873218820797375020705881080211315477112349764897958447771718507812890625) (154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113687426535141699868873218820797375020705881080211315477112349764897958447771718507812890625 : Int) * 154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761 = (113687426535141699868873218820797375020705881080211315477112349764897958447771718507812890625 : Int) * 154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761 := rfl
  have hBridge19 : (q11EdgeS001G039082E2LogP3 * (q11EdgeS001G039082E2LogY ^ 2)) = q11EdgeS001G039082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 3 q11EdgeS001G039082E2LogP3 q11EdgeS001G039082E2LogP4 q11EdgeS001G039082E2LogP3_exact hBridge19
theorem q11EdgeS001G039082E2LogP5_exact : (q11EdgeS001G039082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G039082E2LogP5 := by
  have hBridge1 : q11EdgeS001G039082E2LogP5 = N3.frac (11739255222841633385809686359851843370642497999802121898740078836324037769527191759396882859252241133415283212890625) (544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049) := rfl
  have hBridge2 : q11EdgeS001G039082E2LogP4 = N3.frac (113687426535141699868873218820797375020705881080211315477112349764897958447771718507812890625) (154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761) := rfl
  have hBridge3 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt4 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge8 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge10 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge9.trans hBridge8
  have hInt11 : (154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113687426535141699868873218820797375020705881080211315477112349764897958447771718507812890625 : Int) * (103259046146259058625025 : Int) * (544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049 : Int) = (11739255222841633385809686359851843370642497999802121898740078836324037769527191759396882859252241133415283212890625 : Int) * 154518211786190241717703339598817130383210713454113992458006112578794253592484620762543704953333761 * 3525696450142416577694209 := rfl
  have hBridge15 : (q11EdgeS001G039082E2LogP4 * (q11EdgeS001G039082E2LogY ^ 2)) = N3.frac (11739255222841633385809686359851843370642497999802121898740078836324037769527191759396882859252241133415283212890625) (544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11739255222841633385809686359851843370642497999802121898740078836324037769527191759396882859252241133415283212890625 : Int) * 544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049 = (11739255222841633385809686359851843370642497999802121898740078836324037769527191759396882859252241133415283212890625 : Int) * 544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049 := rfl
  have hBridge19 : (q11EdgeS001G039082E2LogP4 * (q11EdgeS001G039082E2LogY ^ 2)) = q11EdgeS001G039082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 4 q11EdgeS001G039082E2LogP4 q11EdgeS001G039082E2LogP5 q11EdgeS001G039082E2LogP4_exact hBridge19
theorem q11EdgeS001G039082E2LogP6_exact : (q11EdgeS001G039082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G039082E2LogP6 := by
  have hBridge1 : q11EdgeS001G039082E2LogP6 = N3.frac (1212184296778116890352183528923981249027047598536590310993378990240826844155853413735283538433622457346036948049204499777233659668212890625) (1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241) := rfl
  have hBridge2 : q11EdgeS001G039082E2LogP5 = N3.frac (11739255222841633385809686359851843370642497999802121898740078836324037769527191759396882859252241133415283212890625) (544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049) := rfl
  have hBridge3 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hInt4 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge8 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge10 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge9.trans hBridge8
  have hInt11 : (544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11739255222841633385809686359851843370642497999802121898740078836324037769527191759396882859252241133415283212890625 : Int) * (103259046146259058625025 : Int) * (1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241 : Int) = (1212184296778116890352183528923981249027047598536590310993378990240826844155853413735283538433622457346036948049204499777233659668212890625 : Int) * 544784310776925049162766769958811232231010358664831750450580012747295312560251259893220426130146017190144891852104973890049 * 3525696450142416577694209 := rfl
  have hBridge15 : (q11EdgeS001G039082E2LogP5 * (q11EdgeS001G039082E2LogY ^ 2)) = N3.frac (1212184296778116890352183528923981249027047598536590310993378990240826844155853413735283538433622457346036948049204499777233659668212890625) (1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1212184296778116890352183528923981249027047598536590310993378990240826844155853413735283538433622457346036948049204499777233659668212890625 : Int) * 1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241 = (1212184296778116890352183528923981249027047598536590310993378990240826844155853413735283538433622457346036948049204499777233659668212890625 : Int) * 1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241 := rfl
  have hBridge19 : (q11EdgeS001G039082E2LogP5 * (q11EdgeS001G039082E2LogY ^ 2)) = q11EdgeS001G039082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2LogY ^ 2) 5 q11EdgeS001G039082E2LogP5 q11EdgeS001G039082E2LogP6 q11EdgeS001G039082E2LogP5_exact hBridge19
def q11EdgeS001G039082E2LogPositive : QI := ⟨((-1904318896581 : Rat) / 1099511627776), ((-1904318896089 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082E2LogPositive_exact : logPos q11EdgeS001G039082E2LogArgument q11EdgeS001G039082E2LogK = q11EdgeS001G039082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G039082E2LogArgument q11EdgeS001G039082E2LogK q11EdgeS001G039082E2LogDown q11EdgeS001G039082E2LogUp q11EdgeS001G039082E2LogY q11EdgeS001G039082E2LogH0 q11EdgeS001G039082E2LogP6 q11EdgeS001G039082E2LogPositive
    q11EdgeS001G039082E2LogDown_exact q11EdgeS001G039082E2LogUp_exact q11EdgeS001G039082E2LogY_exact q11EdgeS001G039082E2LogH0_exact q11EdgeS001G039082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E2LogDown = N3.frac (778172171521) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G039082E2LogUp = N3.frac (389086085761) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G039082E2LogY = N3.frac (-321339456255) (1877683799297) := rfl
  have hBridge7 : q11EdgeS001G039082E2LogH0 = N3.frac (42365264341278624444452359805744162166125202704760827918688295435277333640860356404575483818000640903441844173318891060014748) (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773) := rfl
  have hBridge8 : q11EdgeS001G039082E2LogP6 = N3.frac (1212184296778116890352183528923981249027047598536590310993378990240826844155853413735283538433622457346036948049204499777233659668212890625) (1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (778172171521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778172171520 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G039082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1877683799297 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1877683799296 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-321339456255 : Int) * 1 < (0 : Int) * 1877683799297 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321339456254 rfl
  have hBridge16 : q11EdgeS001G039082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G039082E2LogY) = N3.frac (321339456255) (1877683799297) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-321339456255) (1877683799297))
  have hInt18 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-321339456255 : Int) * (42365264341278624444452359805744162166125202704760827918688295435277333640860356404575483818000640903441844173318891060014748 : Int) * (78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581 : Int) = (-13613631007525813930434672751229446496103215617399499743214920208004816937280286377431792764179877329153514164668732431944719694600848740 : Int) * 1877683799297 * 41948391929823228785533041286828464881787797617192044784694660981541739067139347011777972812021243323641156672612082989533773 := rfl
  have hBridge22 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0) = N3.frac (-13613631007525813930434672751229446496103215617399499743214920208004816937280286377431792764179877329153514164668732431944719694600848740) (78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13613631007525813930434672751229446496103215617399499743214920208004816937280286377431792764179877329153514164668732431944719694600848740 : Int) * (78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581 : Int) = (-27227262015051627860869345502458892992206431234798999486429840416009633874560572754863585528359754658307028329337464863889439389201697480 : Int) * 1 * 78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0)) = N3.frac (-27227262015051627860869345502458892992206431234798999486429840416009633874560572754863585528359754658307028329337464863889439389201697480) (78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3606550099067783241985126368907748356216615245969440779548782362465892383532360119150696324100411916399550241070608457778283626973151697591180364192959047352577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (321339456255 : Int) * (1212184296778116890352183528923981249027047598536590310993378990240826844155853413735283538433622457346036948049204499777233659668212890625 : Int) * (3606550099067783241985126368907748356216615245969440779548782362465892383532360119150696324100411916399550241070608457778283626973151697591180364192959047352577 : Int) = (389522642807529629928602110636399199792167223101751464256313753629128249602649560445181560748512634853532443265271056943715532825867253981019287109375 : Int) * 1877683799297 * 1920744110599487704871590320709203728378114284747652997659340949642537828323951142605817857805612356264082231270386561550653725479903094761510026241 := rfl
  have hBridge32 : ((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) = N3.frac (389522642807529629928602110636399199792167223101751464256313753629128249602649560445181560748512634853532443265271056943715532825867253981019287109375) (3606550099067783241985126368907748356216615245969440779548782362465892383532360119150696324100411916399550241070608457778283626973151697591180364192959047352577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1877683799297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-321339456255 : Int) * (-321339456255 : Int) * (3525696450142416577694209 : Int) = (103259046146259058625025 : Int) * 1877683799297 * 1877683799297 := rfl
  have hBridge37 : (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) = N3.frac (103259046146259058625025) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G039082E2LogY ^ 2) = (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogY) := pow_two q11EdgeS001G039082E2LogY
  have hBridge39 : (q11EdgeS001G039082E2LogY ^ 2) = N3.frac (103259046146259058625025) (3525696450142416577694209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3525696450142416577694209 - (103259046146259058625025 : Int) * 1) * (3525696450142416577694209 : Int) = (3422437403996157519069184 : Int) * 1 * 3525696450142416577694209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2)) = N3.frac (3422437403996157519069184) (3525696450142416577694209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3606550099067783241985126368907748356216615245969440779548782362465892383532360119150696324100411916399550241070608457778283626973151697591180364192959047352577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3525696450142416577694209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3500923046831510216840151543848955530483917155771270736158237215340849837679794058655955587838906080829733866989194790189375701649178645767250931771758715338752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3422437403996157519069184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (389522642807529629928602110636399199792167223101751464256313753629128249602649560445181560748512634853532443265271056943715532825867253981019287109375 : Int) * 3525696450142416577694209 * (3500923046831510216840151543848955530483917155771270736158237215340849837679794058655955587838906080829733866989194790189375701649178645767250931771758715338752 : Int) = (389522642807529629928602110636399199792167223101751464256313753629128249602649560445181560748512634853532443265271056943715532825867253981019287109375 : Int) * 3606550099067783241985126368907748356216615245969440779548782362465892383532360119150696324100411916399550241070608457778283626973151697591180364192959047352577 * (3422437403996157519069184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2))) = N3.frac (389522642807529629928602110636399199792167223101751464256313753629128249602649560445181560748512634853532443265271056943715532825867253981019287109375) (3500923046831510216840151543848955530483917155771270736158237215340849837679794058655955587838906080829733866989194790189375701649178645767250931771758715338752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3500923046831510216840151543848955530483917155771270736158237215340849837679794058655955587838906080829733866989194790189375701649178645767250931771758715338752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1750461523415755108420075771924477765241958577885635368079118607670424918839897029327977793919453040414866933494597395094687850824589322883625465885879357669376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (389522642807529629928602110636399199792167223101751464256313753629128249602649560445181560748512634853532443265271056943715532825867253981019287109375 : Int) * (1750461523415755108420075771924477765241958577885635368079118607670424918839897029327977793919453040414866933494597395094687850824589322883625465885879357669376 : Int) = (389522642807529629928602110636399199792167223101751464256313753629128249602649560445181560748512634853532443265271056943715532825867253981019287109375 : Int) * 1 * 3500923046831510216840151543848955530483917155771270736158237215340849837679794058655955587838906080829733866989194790189375701649178645767250931771758715338752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2)))) = N3.frac (389522642807529629928602110636399199792167223101751464256313753629128249602649560445181560748512634853532443265271056943715532825867253981019287109375) (1750461523415755108420075771924477765241958577885635368079118607670424918839897029327977793919453040414866933494597395094687850824589322883625465885879357669376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G039082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G039082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G039082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G039082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((389086085761 : Int) * 1099511627776 - (778172171521 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G039082E2LogUp - q11EdgeS001G039082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (778172171521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (778172171521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (778172171521 : Int) = (1 : Int) * 1099511627776 * (778172171521 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G039082E2LogUp - q11EdgeS001G039082E2LogDown) / q11EdgeS001G039082E2LogDown) = N3.frac (1) (778172171521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1750461523415755108420075771924477765241958577885635368079118607670424918839897029327977793919453040414866933494597395094687850824589322883625465885879357669376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27227262015051627860869345502458892992206431234798999486429840416009633874560572754863585528359754658307028329337464863889439389201697480 : Int) * 1750461523415755108420075771924477765241958577885635368079118607670424918839897029327977793919453040414866933494597395094687850824589322883625465885879357669376 - (389522642807529629928602110636399199792167223101751464256313753629128249602649560445181560748512634853532443265271056943715532825867253981019287109375 : Int) * 78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581) * (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 : Int) = (-46591799994351484469698076157397042552658499282481142157239644900588663508182455832038872732093702573306021910305500784660550776068107811608883440022426286650035 : Int) * 78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581 * 1750461523415755108420075771924477765241958577885635368079118607670424918839897029327977793919453040414866933494597395094687850824589322883625465885879357669376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2))))) = N3.frac (-46591799994351484469698076157397042552658499282481142157239644900588663508182455832038872732093702573306021910305500784660550776068107811608883440022426286650035) (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G039082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-46591799994351484469698076157397042552658499282481142157239644900588663508182455832038872732093702573306021910305500784660550776068107811608883440022426286650035 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952) * (64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000 : Int) = (-111314883383766782226465021763022888343289167944567776579071553631627227457963446877653992299994016707601386682447907386358673472375591364369413787744951483003728362893670412111 : Int) * 134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2))))) + ((q11EdgeS001G039082E2LogK : Rat) * L2.hi)) = N3.frac (-111314883383766782226465021763022888343289167944567776579071553631627227457963446877653992299994016707601386682447907386358673472375591364369413787744951483003728362893670412111) (64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1750461523415755108420075771924477765241958577885635368079118607670424918839897029327977793919453040414866933494597395094687850824589322883625465885879357669376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27227262015051627860869345502458892992206431234798999486429840416009633874560572754863585528359754658307028329337464863889439389201697480 : Int) * 1750461523415755108420075771924477765241958577885635368079118607670424918839897029327977793919453040414866933494597395094687850824589322883625465885879357669376 + (389522642807529629928602110636399199792167223101751464256313753629128249602649560445181560748512634853532443265271056943715532825867253981019287109375 : Int) * 78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581) * (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 : Int) = (-46591799934364997477338513148392317514653022514487389799569919405116345449296705393230840423535742218035076142861504521808808006735915756425326326945456071806285 : Int) * 78765815933190094027623336152779233862761451811583282256209645387892675800170821662394947796692818957808222840905878772856840773335157581 * 1750461523415755108420075771924477765241958577885635368079118607670424918839897029327977793919453040414866933494597395094687850824589322883625465885879357669376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2))))) = N3.frac (-46591799934364997477338513148392317514653022514487389799569919405116345449296705393230840423535742218035076142861504521808808006735915756425326326945456071806285) (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (778172171521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-46591799934364997477338513148392317514653022514487389799569919405116345449296705393230840423535742218035076142861504521808808006735915756425326326945456071806285 : Int) * 778172171521 + (1 : Int) * 134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952) * (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 : Int) = (-46591799934191789616358899874894816254169130664785759751426441567665717599127998179447972296685983675277995610698004939886723675040012655696313155408866518666573 : Int) * 134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 * 778172171521 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2))))) + ((q11EdgeS001G039082E2LogUp - q11EdgeS001G039082E2LogDown) / q11EdgeS001G039082E2LogDown)) = N3.frac (-46591799934191789616358899874894816254169130664785759751426441567665717599127998179447972296685983675277995610698004939886723675040012655696313155408866518666573) (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G039082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-46591799934191789616358899874894816254169130664785759751426441567665717599127998179447972296685983675277995610698004939886723675040012655696313155408866518666573 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952) * (64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000 : Int) = (-111314883355080404294103062612180101275310280249936318305345822280767903119175108255478706067565912764470638467787696007785390940262390626055189442709137901676509200073605189809 : Int) * 134785537303013143348345834438184787923630810497193923342092132790622718750672071258254290131797884111944753879083999422290964513493377862039160873212710540541952 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2))))) + ((q11EdgeS001G039082E2LogUp - q11EdgeS001G039082E2LogDown) / q11EdgeS001G039082E2LogDown)) + ((q11EdgeS001G039082E2LogK : Rat) * L2.lo)) = N3.frac (-111314883355080404294103062612180101275310280249936318305345822280767903119175108255478706067565912764470638467787696007785390940262390626055189442709137901676509200073605189809) (64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1904318896581 : Int) * 64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000 ≤ (-111314883383766782226465021763022888343289167944567776579071553631627227457963446877653992299994016707601386682447907386358673472375591364369413787744951483003728362893670412111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26220110724562451036412290401854846139117225264886544508237629332498456962659249966529590394019671449319010020494194579100142635069016360520889622765007693840807572585645604864 rfl
  have hInt115 : (-111314883383766782226465021763022888343289167944567776579071553631627227457963446877653992299994016707601386682447907386358673472375591364369413787744951483003728362893670412111 : Int) * 1099511627776 < ((-1904318896581 : Int)+1) * 64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38050641849887633339134086035420462433475896500819481255317960720403153769739770828460133828067179724055525482456473480387660115276870757837322310949244082159192427414354395135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2))))) + ((q11EdgeS001G039082E2LogK : Rat) * L2.hi))) = N3.frac (-1904318896581) 1099511627776 := root129_rdn_cert (-1904318896581 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1904318896089 : Int)-1) * 64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000 < (-111314883355080404294103062612180101275310280249936318305345822280767903119175108255478706067565912764470638467787696007785390940262390626055189442709137901676509200073605189809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10286692078393957006712991081707512522025141264029744361853993486508681349378055042321840750388848420276957667063022757921329096556261031813685990646285885630698740344963465215 rfl
  have hInt119 : (-111314883355080404294103062612180101275310280249936318305345822280767903119175108255478706067565912764470638467787696007785390940262390626055189442709137901676509200073605189809 : Int) * 1099511627776 ≤ (-1904318896089 : Int) * 64270752574450084375546376437275308572593121765706025763555590052901610732399020794989724222086851173374535502950668059487802750345887118358211933714251776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53984060496056127368833385355567796050567980501676281401701596566392929383020965752667883471698002753097577835887645301566473653789626086544525943067965890369301259655036534784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2))))) + ((q11EdgeS001G039082E2LogUp - q11EdgeS001G039082E2LogDown) / q11EdgeS001G039082E2LogDown)) + ((q11EdgeS001G039082E2LogK : Rat) * L2.lo))) = N3.frac (-1904318896089) 1099511627776 := root129_rup_cert (-1904318896089 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G039082E2LogPositive.lo = N3.frac (-1904318896581) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G039082E2LogPositive.hi = N3.frac (-1904318896089) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1904318896581 : Int) * 1099511627776 = (-1904318896581 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2))))) + ((q11EdgeS001G039082E2LogK : Rat) * L2.hi))) = q11EdgeS001G039082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1904318896089 : Int) * 1099511627776 = (-1904318896089 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G039082E2LogY * q11EdgeS001G039082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G039082E2LogY) * q11EdgeS001G039082E2LogP6) / ((1 : Rat) - (q11EdgeS001G039082E2LogY ^ 2))))) + ((q11EdgeS001G039082E2LogUp - q11EdgeS001G039082E2LogDown) / q11EdgeS001G039082E2LogDown)) + ((q11EdgeS001G039082E2LogK : Rat) * L2.lo))) = q11EdgeS001G039082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G039082E2LogValue : QI := ⟨((-1904318896581 : Rat) / 1099511627776), ((-1904318896089 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G039082E2LogValue_exact : logI q11EdgeS001G039082E2LogArgument = q11EdgeS001G039082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G039082E2LogArgument q11EdgeS001G039082E2LogK q11EdgeS001G039082E2LogPositive q11EdgeS001G039082E2LogValue q11EdgeS001G039082E2LogK_exact q11EdgeS001G039082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E2LogArgument = N3.frac (4456432559954013725761331384240856571764721) (25186711102710811757916620610892518025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25186711102710811757916620610892518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25186711102710811757916620610892518024999999 rfl
  have hInt7 : (0 : Int) * 25186711102710811757916620610892518025000000 < (4456432559954013725761331384240856571764721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4456432559954013725761331384240856571764720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G039082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082E2LogPositive.lo = N3.frac (-1904318896581) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G039082E2LogPositive.hi = N3.frac (-1904318896089) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G039082E2LogValue.lo = N3.frac (-1904318896581) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G039082E2LogValue.hi = N3.frac (-1904318896089) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1904318896581 : Int) * 1099511627776 = (-1904318896581 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G039082E2LogPositive.lo = q11EdgeS001G039082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1904318896089 : Int) * 1099511627776 = (-1904318896089 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G039082E2LogPositive.hi = q11EdgeS001G039082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G039082E2AtanMagnitude : Rat := ((1991928058283667305689 : Rat) / 699038747550000000000)
def q11EdgeS001G039082E2AtanReduced : Rat := ((699038747550000000000 : Rat) / 1991928058283667305689)
def q11EdgeS001G039082E2AtanRatio : Rat := ((804226931916332694311 : Rat) / 8666750980684669222756)
def q11EdgeS001G039082E2AtanDown : Rat := ((51014322725 : Rat) / 549755813888)
def q11EdgeS001G039082E2AtanUp : Rat := ((102028645451 : Rat) / 1099511627776)
def q11EdgeS001G039082E2AtanIndex : Nat := 1
theorem q11EdgeS001G039082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G039082E2AtanArgument = q11EdgeS001G039082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G039082E2AtanArgument = N3.frac (1991928058283667305689) (699038747550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (0 : Int) * 699038747550000000000 ≤ (1991928058283667305689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1991928058283667305689 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G039082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G039082E2AtanMagnitude = N3.frac (1991928058283667305689) (699038747550000000000) := rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1991928058283667305689 : Int) * 699038747550000000000 = (1991928058283667305689 : Int) * 699038747550000000000 := rfl
  have hBridge11 : q11EdgeS001G039082E2AtanArgument = q11EdgeS001G039082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G039082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G039082E2AtanMagnitude = q11EdgeS001G039082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G039082E2AtanMagnitude = N3.frac (1991928058283667305689) (699038747550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt5 : (1 : Int) * 699038747550000000000 < (1991928058283667305689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1292889310733667305688 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G039082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (699038747550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1991928058283667305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1991928058283667305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 699038747550000000000 * (1991928058283667305689 : Int) = (699038747550000000000 : Int) * 1 * (1991928058283667305689 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G039082E2AtanMagnitude) = N3.frac (699038747550000000000) (1991928058283667305689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G039082E2AtanReduced = N3.frac (699038747550000000000) (1991928058283667305689) := rfl
  have hInt14 : (1991928058283667305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1991928058283667305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (699038747550000000000 : Int) * 1991928058283667305689 = (699038747550000000000 : Int) * 1991928058283667305689 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G039082E2AtanMagnitude) = q11EdgeS001G039082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G039082E2AtanIndex_exact : atIdx q11EdgeS001G039082E2AtanReduced = q11EdgeS001G039082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G039082E2AtanReduced = N3.frac (699038747550000000000) (1991928058283667305689) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1991928058283667305689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1991928058283667305688 rfl
  have hInt12 : (1 : Int) * 1991928058283667305689 ≤ (699038747550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3600381922116332694311 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G039082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1991928058283667305689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1991928058283667305688 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (699038747550000000000 : Int) * 8 < (3 : Int) * 1991928058283667305689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383474194451001917066 rfl
  have hBridge25 : q11EdgeS001G039082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G039082E2AtanIndex]
theorem q11EdgeS001G039082E2AtanRatio_exact : (q11EdgeS001G039082E2AtanReduced - (q11EdgeS001G039082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G039082E2AtanReduced * ((q11EdgeS001G039082E2AtanIndex : Rat) / 4)) = q11EdgeS001G039082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G039082E2AtanReduced = N3.frac (699038747550000000000) (1991928058283667305689) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G039082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G039082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G039082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G039082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1991928058283667305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7967712233134669222756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((699038747550000000000 : Int) * 4 - (1 : Int) * 1991928058283667305689) * (7967712233134669222756 : Int) = (804226931916332694311 : Int) * 1991928058283667305689 * 4 := rfl
  have hBridge16 : (q11EdgeS001G039082E2AtanReduced - ((q11EdgeS001G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (804226931916332694311) (7967712233134669222756) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1991928058283667305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1991928058283667305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (699038747550000000000 : Int) * (1 : Int) * (1991928058283667305689 : Int) = (174759686887500000000 : Int) * 1991928058283667305689 * 4 := rfl
  have hBridge22 : (q11EdgeS001G039082E2AtanReduced * ((q11EdgeS001G039082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (174759686887500000000) (1991928058283667305689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1991928058283667305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1991928058283667305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1991928058283667305689 + (174759686887500000000 : Int) * 1) * (1991928058283667305689 : Int) = (2166687745171167305689 : Int) * 1 * 1991928058283667305689 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G039082E2AtanReduced * ((q11EdgeS001G039082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2166687745171167305689) (1991928058283667305689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7967712233134669222756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1991928058283667305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8666750980684669222756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2166687745171167305689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (804226931916332694311 : Int) * 1991928058283667305689 * (8666750980684669222756 : Int) = (804226931916332694311 : Int) * 7967712233134669222756 * (2166687745171167305689 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082E2AtanReduced - ((q11EdgeS001G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082E2AtanReduced * ((q11EdgeS001G039082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (804226931916332694311) (8666750980684669222756) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G039082E2AtanRatio = N3.frac (804226931916332694311) (8666750980684669222756) := rfl
  have hInt35 : (8666750980684669222756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8666750980684669222756 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (804226931916332694311 : Int) * 8666750980684669222756 = (804226931916332694311 : Int) * 8666750980684669222756 := rfl
  have hBridge38 : ((q11EdgeS001G039082E2AtanReduced - ((q11EdgeS001G039082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G039082E2AtanReduced * ((q11EdgeS001G039082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G039082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G039082E2AtanDown_exact : rdn q11EdgeS001G039082E2AtanRatio = q11EdgeS001G039082E2AtanDown := by
  have hBridge1 : q11EdgeS001G039082E2AtanRatio = N3.frac (804226931916332694311) (8666750980684669222756) := rfl
  have hInt2 : 0 < (8666750980684669222756 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102028645450 : Int) * 8666750980684669222756 ≤ (804226931916332694311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 909373383156428922136 rfl
  have hInt4 : (804226931916332694311 : Int) * 1099511627776 < ((102028645450 : Int)+1) * 8666750980684669222756 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7757377597528240300619 rfl
  have hBridge5 : (rdn q11EdgeS001G039082E2AtanRatio) = N3.frac (102028645450) 1099511627776 := root129_rdn_cert (102028645450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102028645450 : Int) * 549755813888 = (51014322725 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G039082E2AtanRatio) = q11EdgeS001G039082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G039082E2AtanUp_exact : rup q11EdgeS001G039082E2AtanRatio = q11EdgeS001G039082E2AtanUp := by
  have hBridge1 : q11EdgeS001G039082E2AtanRatio = N3.frac (804226931916332694311) (8666750980684669222756) := rfl
  have hInt2 : 0 < (8666750980684669222756 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102028645451 : Int)-1) * 8666750980684669222756 < (804226931916332694311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 909373383156428922135 rfl
  have hInt4 : (804226931916332694311 : Int) * 1099511627776 ≤ (102028645451 : Int) * 8666750980684669222756 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7757377597528240300620 rfl
  have hBridge5 : (rup q11EdgeS001G039082E2AtanRatio) = N3.frac (102028645451) 1099511627776 := root129_rup_cert (102028645451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G039082E2AtanUp = N3.frac (102028645451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102028645451 : Int) * 1099511627776 = (102028645451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G039082E2AtanRatio) = q11EdgeS001G039082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G039082E2AtanH0 : Rat := ((1742567566070272848884854314992544495431421755495189085299976568127224263416140875143695421288650998577639027869365508857 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G039082E2AtanH1 : Rat := ((1917497521073114126105700475611092313718523427738860838251684155839987634985492285789394958259551 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G039082E2AtanH2 : Rat := ((19014752580418467906679450690668365533808902545276819022647267592190526637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G039082E2AtanH3 : Rat := ((8982904055540224083440536554301736860513626889039 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G039082E2AtanH4 : Rat := ((3301123853832416167611359 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G039082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G039082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G039082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G039082E2AtanP1 : Rat := ((2602461123090451425625 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G039082E2AtanP2 : Rat := ((6772803897197213766426158414147594906640625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G039082E2AtanP3 : Rat := ((17625958836771247259024523850009570718336780223392508310791015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G039082E2AtanP4 : Rat := ((45870872629889766940625160209824332801460833093742075148366177892403754809722900390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G039082E2AtanP5 : Rat := ((119377162701521972062543951168092889244938130766362147598896584896298453091428388150045463123416900634765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G039082E2AtanP6 : Rat := ((310674424915554419776482996124090704360070695704377569007656289935442577556295582566649094636990103371207985262930393218994140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G039082E2AtanH6_exact : hsum (-q11EdgeS001G039082E2AtanDown ^ 2) 6 0 = q11EdgeS001G039082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge8 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (-2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G039082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G039082E2AtanH5_exact : hsum (-q11EdgeS001G039082E2AtanDown ^ 2) 5 1 = q11EdgeS001G039082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge8 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (-2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2602461123090451425625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH6)) = q11EdgeS001G039082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E2AtanDown ^ 2) 5 0 q11EdgeS001G039082E2AtanH6 q11EdgeS001G039082E2AtanH5 q11EdgeS001G039082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_36dce9bc6e55f24c : q11EdgeS001G039082E2AtanH4 = N3.frac (3301123853832416167611359) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanH4_exact : hsum (-q11EdgeS001G039082E2AtanDown ^ 2) 4 2 = q11EdgeS001G039082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge8 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (-2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E2AtanH4 = N3.frac (3301123853832416167611359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36dce9bc6e55f24c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2602461123090451425625 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2602461123090451425625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH5) = N3.frac (-2602461123090451425625) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2602461123090451425625 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3301123853832416167611359 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH5)) = N3.frac (3301123853832416167611359) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3301123853832416167611359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3301123853832416167611359 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH5)) = q11EdgeS001G039082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E2AtanDown ^ 2) 4 1 q11EdgeS001G039082E2AtanH5 q11EdgeS001G039082E2AtanH4 q11EdgeS001G039082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d1e7239be8174e5a : q11EdgeS001G039082E2AtanH3 = N3.frac (8982904055540224083440536554301736860513626889039) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanH3_exact : hsum (-q11EdgeS001G039082E2AtanDown ^ 2) 3 3 = q11EdgeS001G039082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge8 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (-2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E2AtanH3 = N3.frac (8982904055540224083440536554301736860513626889039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1e7239be8174e5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E2AtanH4 = N3.frac (3301123853832416167611359) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36dce9bc6e55f24c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2602461123090451425625 : Int) * (3301123853832416167611359 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8591046492105388992109049732894903372493674375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH4) = N3.frac (-8591046492105388992109049732894903372493674375) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8591046492105388992109049732894903372493674375 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8982904055540224083440536554301736860513626889039 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH4)) = N3.frac (8982904055540224083440536554301736860513626889039) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8982904055540224083440536554301736860513626889039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8982904055540224083440536554301736860513626889039 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH4)) = q11EdgeS001G039082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E2AtanDown ^ 2) 3 2 q11EdgeS001G039082E2AtanH4 q11EdgeS001G039082E2AtanH3 q11EdgeS001G039082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_86b9d295669401a3 : q11EdgeS001G039082E2AtanH2 = N3.frac (19014752580418467906679450690668365533808902545276819022647267592190526637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanH2_exact : hsum (-q11EdgeS001G039082E2AtanDown ^ 2) 2 4 = q11EdgeS001G039082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge8 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (-2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E2AtanH2 = N3.frac (19014752580418467906679450690668365533808902545276819022647267592190526637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86b9d295669401a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E2AtanH3 = N3.frac (8982904055540224083440536554301736860513626889039) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d1e7239be8174e5a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2602461123090451425625 : Int) * (8982904055540224083440536554301736860513626889039 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-23377658576994982417938511912709804077114305115898501652649911236224375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH3) = N3.frac (-23377658576994982417938511912709804077114305115898501652649911236224375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-23377658576994982417938511912709804077114305115898501652649911236224375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19014752580418467906679450690668365533808902545276819022647267592190526637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH3)) = N3.frac (19014752580418467906679450690668365533808902545276819022647267592190526637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19014752580418467906679450690668365533808902545276819022647267592190526637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19014752580418467906679450690668365533808902545276819022647267592190526637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH3)) = q11EdgeS001G039082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E2AtanDown ^ 2) 2 3 q11EdgeS001G039082E2AtanH3 q11EdgeS001G039082E2AtanH2 q11EdgeS001G039082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fa5b884ebf98d02d : q11EdgeS001G039082E2AtanH1 = N3.frac (1917497521073114126105700475611092313718523427738860838251684155839987634985492285789394958259551) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanH1_exact : hsum (-q11EdgeS001G039082E2AtanDown ^ 2) 1 5 = q11EdgeS001G039082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge8 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (-2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E2AtanH1 = N3.frac (1917497521073114126105700475611092313718523427738860838251684155839987634985492285789394958259551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa5b884ebf98d02d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E2AtanH2 = N3.frac (19014752580418467906679450690668365533808902545276819022647267592190526637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_86b9d295669401a3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2602461123090451425625 : Int) * (19014752580418467906679450690668365533808902545276819022647267592190526637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-9897030871144581055432392065339477192510731106400059630216669968343445699382585520387237374625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH2) = N3.frac (-9897030871144581055432392065339477192510731106400059630216669968343445699382585520387237374625) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-9897030871144581055432392065339477192510731106400059630216669968343445699382585520387237374625 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1917497521073114126105700475611092313718523427738860838251684155839987634985492285789394958259551 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH2)) = N3.frac (1917497521073114126105700475611092313718523427738860838251684155839987634985492285789394958259551) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1917497521073114126105700475611092313718523427738860838251684155839987634985492285789394958259551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1917497521073114126105700475611092313718523427738860838251684155839987634985492285789394958259551 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH2)) = q11EdgeS001G039082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E2AtanDown ^ 2) 1 4 q11EdgeS001G039082E2AtanH2 q11EdgeS001G039082E2AtanH1 q11EdgeS001G039082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e1b891e5154b4781 : q11EdgeS001G039082E2AtanH0 = N3.frac (1742567566070272848884854314992544495431421755495189085299976568127224263416140875143695421288650998577639027869365508857) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanH0_exact : hsum (-q11EdgeS001G039082E2AtanDown ^ 2) 0 6 = q11EdgeS001G039082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge8 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (-2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G039082E2AtanH0 = N3.frac (1742567566070272848884854314992544495431421755495189085299976568127224263416140875143695421288650998577639027869365508857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1b891e5154b4781
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G039082E2AtanH1 = N3.frac (1917497521073114126105700475611092313718523427738860838251684155839987634985492285789394958259551) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa5b884ebf98d02d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2602461123090451425625 : Int) * (1917497521073114126105700475611092313718523427738860838251684155839987634985492285789394958259551 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-4990212752215093138145671529025064051474840628494405316866140937881988593303409893750115648004779923416536756722394375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH1) = N3.frac (-4990212752215093138145671529025064051474840628494405316866140937881988593303409893750115648004779923416536756722394375) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-4990212752215093138145671529025064051474840628494405316866140937881988593303409893750115648004779923416536756722394375 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1742567566070272848884854314992544495431421755495189085299976568127224263416140875143695421288650998577639027869365508857 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH1)) = N3.frac (1742567566070272848884854314992544495431421755495189085299976568127224263416140875143695421288650998577639027869365508857) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1742567566070272848884854314992544495431421755495189085299976568127224263416140875143695421288650998577639027869365508857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1742567566070272848884854314992544495431421755495189085299976568127224263416140875143695421288650998577639027869365508857 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G039082E2AtanDown ^ 2)) * q11EdgeS001G039082E2AtanH1)) = q11EdgeS001G039082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G039082E2AtanDown ^ 2) 0 5 q11EdgeS001G039082E2AtanH1 q11EdgeS001G039082E2AtanH0 q11EdgeS001G039082E2AtanH1_exact hBridge33
theorem q11EdgeS001G039082E2AtanP0_exact : (q11EdgeS001G039082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G039082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G039082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G039082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_da323123d752f853 : q11EdgeS001G039082E2AtanP1 = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanP1_exact : (q11EdgeS001G039082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G039082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G039082E2AtanP1 = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da323123d752f853
  have hBridge2 : q11EdgeS001G039082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge10 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2602461123090451425625 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E2AtanP0 * (q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2602461123090451425625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2602461123090451425625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E2AtanP0 * (q11EdgeS001G039082E2AtanDown ^ 2)) = q11EdgeS001G039082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2AtanDown ^ 2) 0 q11EdgeS001G039082E2AtanP0 q11EdgeS001G039082E2AtanP1 q11EdgeS001G039082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb0223d055e5dd9b : q11EdgeS001G039082E2AtanP2 = N3.frac (6772803897197213766426158414147594906640625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanP2_exact : (q11EdgeS001G039082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G039082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G039082E2AtanP2 = N3.frac (6772803897197213766426158414147594906640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cb0223d055e5dd9b
  have hBridge2 : q11EdgeS001G039082E2AtanP1 = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_da323123d752f853
  have hBridge3 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge10 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2602461123090451425625 : Int) * (2602461123090451425625 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6772803897197213766426158414147594906640625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E2AtanP1 * (q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (6772803897197213766426158414147594906640625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6772803897197213766426158414147594906640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6772803897197213766426158414147594906640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E2AtanP1 * (q11EdgeS001G039082E2AtanDown ^ 2)) = q11EdgeS001G039082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2AtanDown ^ 2) 1 q11EdgeS001G039082E2AtanP1 q11EdgeS001G039082E2AtanP2 q11EdgeS001G039082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6ac1bf98cec6eb88 : q11EdgeS001G039082E2AtanP3 = N3.frac (17625958836771247259024523850009570718336780223392508310791015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanP3_exact : (q11EdgeS001G039082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G039082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G039082E2AtanP3 = N3.frac (17625958836771247259024523850009570718336780223392508310791015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6ac1bf98cec6eb88
  have hBridge2 : q11EdgeS001G039082E2AtanP2 = N3.frac (6772803897197213766426158414147594906640625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cb0223d055e5dd9b
  have hBridge3 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge10 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6772803897197213766426158414147594906640625 : Int) * (2602461123090451425625 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (17625958836771247259024523850009570718336780223392508310791015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E2AtanP2 * (q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (17625958836771247259024523850009570718336780223392508310791015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17625958836771247259024523850009570718336780223392508310791015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (17625958836771247259024523850009570718336780223392508310791015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E2AtanP2 * (q11EdgeS001G039082E2AtanDown ^ 2)) = q11EdgeS001G039082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2AtanDown ^ 2) 2 q11EdgeS001G039082E2AtanP2 q11EdgeS001G039082E2AtanP3 q11EdgeS001G039082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e3d25a1a1242255b : q11EdgeS001G039082E2AtanP4 = N3.frac (45870872629889766940625160209824332801460833093742075148366177892403754809722900390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanP4_exact : (q11EdgeS001G039082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G039082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G039082E2AtanP4 = N3.frac (45870872629889766940625160209824332801460833093742075148366177892403754809722900390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e3d25a1a1242255b
  have hBridge2 : q11EdgeS001G039082E2AtanP3 = N3.frac (17625958836771247259024523850009570718336780223392508310791015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6ac1bf98cec6eb88
  have hBridge3 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge10 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17625958836771247259024523850009570718336780223392508310791015625 : Int) * (2602461123090451425625 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (45870872629889766940625160209824332801460833093742075148366177892403754809722900390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E2AtanP3 * (q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (45870872629889766940625160209824332801460833093742075148366177892403754809722900390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45870872629889766940625160209824332801460833093742075148366177892403754809722900390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (45870872629889766940625160209824332801460833093742075148366177892403754809722900390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E2AtanP3 * (q11EdgeS001G039082E2AtanDown ^ 2)) = q11EdgeS001G039082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2AtanDown ^ 2) 3 q11EdgeS001G039082E2AtanP3 q11EdgeS001G039082E2AtanP4 q11EdgeS001G039082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b9ea3a8df108db3e : q11EdgeS001G039082E2AtanP5 = N3.frac (119377162701521972062543951168092889244938130766362147598896584896298453091428388150045463123416900634765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanP5_exact : (q11EdgeS001G039082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G039082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G039082E2AtanP5 = N3.frac (119377162701521972062543951168092889244938130766362147598896584896298453091428388150045463123416900634765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b9ea3a8df108db3e
  have hBridge2 : q11EdgeS001G039082E2AtanP4 = N3.frac (45870872629889766940625160209824332801460833093742075148366177892403754809722900390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e3d25a1a1242255b
  have hBridge3 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge10 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45870872629889766940625160209824332801460833093742075148366177892403754809722900390625 : Int) * (2602461123090451425625 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (119377162701521972062543951168092889244938130766362147598896584896298453091428388150045463123416900634765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E2AtanP4 * (q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (119377162701521972062543951168092889244938130766362147598896584896298453091428388150045463123416900634765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119377162701521972062543951168092889244938130766362147598896584896298453091428388150045463123416900634765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (119377162701521972062543951168092889244938130766362147598896584896298453091428388150045463123416900634765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E2AtanP4 * (q11EdgeS001G039082E2AtanDown ^ 2)) = q11EdgeS001G039082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2AtanDown ^ 2) 4 q11EdgeS001G039082E2AtanP4 q11EdgeS001G039082E2AtanP5 q11EdgeS001G039082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a5490d81b674c96 : q11EdgeS001G039082E2AtanP6 = N3.frac (310674424915554419776482996124090704360070695704377569007656289935442577556295582566649094636990103371207985262930393218994140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanP6_exact : (q11EdgeS001G039082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G039082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G039082E2AtanP6 = N3.frac (310674424915554419776482996124090704360070695704377569007656289935442577556295582566649094636990103371207985262930393218994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7a5490d81b674c96
  have hBridge2 : q11EdgeS001G039082E2AtanP5 = N3.frac (119377162701521972062543951168092889244938130766362147598896584896298453091428388150045463123416900634765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b9ea3a8df108db3e
  have hBridge3 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51014322725 : Int) * (51014322725 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2602461123090451425625 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G039082E2AtanDown ^ 2) = (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanDown) := pow_two q11EdgeS001G039082E2AtanDown
  have hBridge10 : (q11EdgeS001G039082E2AtanDown ^ 2) = N3.frac (2602461123090451425625) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119377162701521972062543951168092889244938130766362147598896584896298453091428388150045463123416900634765625 : Int) * (2602461123090451425625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (310674424915554419776482996124090704360070695704377569007656289935442577556295582566649094636990103371207985262930393218994140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G039082E2AtanP5 * (q11EdgeS001G039082E2AtanDown ^ 2)) = N3.frac (310674424915554419776482996124090704360070695704377569007656289935442577556295582566649094636990103371207985262930393218994140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310674424915554419776482996124090704360070695704377569007656289935442577556295582566649094636990103371207985262930393218994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (310674424915554419776482996124090704360070695704377569007656289935442577556295582566649094636990103371207985262930393218994140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G039082E2AtanP5 * (q11EdgeS001G039082E2AtanDown ^ 2)) = q11EdgeS001G039082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G039082E2AtanDown ^ 2) 5 q11EdgeS001G039082E2AtanP5 q11EdgeS001G039082E2AtanP6 q11EdgeS001G039082E2AtanP5_exact hBridge19
def q11EdgeS001G039082E2AtanSeries : QI := ⟨((349272799940963839505939925933284072918458853633165213243883171138221875047735528699289940801881851225519430451064105085756047739992016535386324136407632775 : Rat) / (9009 * 2 ^ 507)), ((349272799944418891050770947279907168548232671112274199891136099978884174251924942942342380418959755318510956765541370865337307674428451688561222898898400377 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G039082E2AtanShifted : QI := ⟨((607489541159898678374975974754463258830576187431113051592986449278892885772826599004226242594013283074309630787976372070282594595484050801367907898066968493206423494314547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((607489541161546175338658366492962136932474722649190361145373104732584179346413009077724980585470836288200198406102701416383868369433942585646653815449957073691034908505549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS001G039082E2AtanPositive : QI := ⟨((2219826496248182453808432530463263260641918931395234267503037823816319281857774204375473987639613068922575781329963350147364815158365385466978318349908312475074214082234931 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2219826496249829950781114548662497106427822845635137700334940997883536567462749460864737517309479348047398777006489359227283330795506557976269893327417607667502623319012813 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS001G039082E2AtanValue : QI := ⟨((1356014638451 : Rat) / 1099511627776), ((1356014638453 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_285b79d96ce661d4 : q11EdgeS001G039082E2AtanSeries.lo = N3.frac (349272799940963839505939925933284072918458853633165213243883171138221875047735528699289940801881851225519430451064105085756047739992016535386324136407632775) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a53a598ebfa15a89 : q11EdgeS001G039082E2AtanSeries.hi = N3.frac (349272799944418891050770947279907168548232671112274199891136099978884174251924942942342380418959755318510956765541370865337307674428451688561222898898400377) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanSeries_exact : atser q11EdgeS001G039082E2AtanRatio = q11EdgeS001G039082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G039082E2AtanRatio q11EdgeS001G039082E2AtanDown q11EdgeS001G039082E2AtanUp q11EdgeS001G039082E2AtanH0 q11EdgeS001G039082E2AtanP6 q11EdgeS001G039082E2AtanSeries
    q11EdgeS001G039082E2AtanDown_exact q11EdgeS001G039082E2AtanUp_exact q11EdgeS001G039082E2AtanH0_exact q11EdgeS001G039082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E2AtanDown = N3.frac (51014322725) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G039082E2AtanUp = N3.frac (102028645451) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G039082E2AtanH0 = N3.frac (1742567566070272848884854314992544495431421755495189085299976568127224263416140875143695421288650998577639027869365508857) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1b891e5154b4781
  have hBridge7 : q11EdgeS001G039082E2AtanP6 = N3.frac (310674424915554419776482996124090704360070695704377569007656289935442577556295582566649094636990103371207985262930393218994140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7a5490d81b674c96
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (51014322725 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51014322725 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G039082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (51014322725 : Int) * (1742567566070272848884854314992544495431421755495189085299976568127224263416140875143695421288650998577639027869365508857 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (88895904185626659141817114389638470858860837540417618182390558081380167432361421578644408970724077421333193336283081209814843875325 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanH0) = N3.frac (88895904185626659141817114389638470858860837540417618182390558081380167432361421578644408970724077421333193336283081209814843875325) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51014322725 : Int) * (310674424915554419776482996124090704360070695704377569007656289935442577556295582566649094636990103371207985262930393218994140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (15848845375045874042777625929749287339397211074478388500607535970642837067162704704546920735640479856009914633300175058884918689727783203125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanP6) = N3.frac (15848845375045874042777625929749287339397211074478388500607535970642837067162704704546920735640479856009914633300175058884918689727783203125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15848845375045874042777625929749287339397211074478388500607535970642837067162704704546920735640479856009914633300175058884918689727783203125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (15848845375045874042777625929749287339397211074478388500607535970642837067162704704546920735640479856009914633300175058884918689727783203125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanP6) / (13 : Rat)) = N3.frac (15848845375045874042777625929749287339397211074478388500607535970642837067162704704546920735640479856009914633300175058884918689727783203125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((88895904185626659141817114389638470858860837540417618182390558081380167432361421578644408970724077421333193336283081209814843875325 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (15848845375045874042777625929749287339397211074478388500607535970642837067162704704546920735640479856009914633300175058884918689727783203125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (349272799940963839505939925933284072918458853633165213243883171138221875047735528699289940801881851225519430451064105085756047739992016535386324136407632775 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanH0) - ((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanP6) / (13 : Rat))) = N3.frac (349272799940963839505939925933284072918458853633165213243883171138221875047735528699289940801881851225519430451064105085756047739992016535386324136407632775) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((88895904185626659141817114389638470858860837540417618182390558081380167432361421578644408970724077421333193336283081209814843875325 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (15848845375045874042777625929749287339397211074478388500607535970642837067162704704546920735640479856009914633300175058884918689727783203125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (349272799940985806005629739514707362707997486145417617778432398184683717092590839671465028310602353257659028156144534827437801782623631032690286843927164025 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanH0) + ((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanP6) / (13 : Rat))) = N3.frac (349272799940985806005629739514707362707997486145417617778432398184683717092590839671465028310602353257659028156144534827437801782623631032690286843927164025) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((102028645451 : Int) * 549755813888 - (51014322725 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G039082E2AtanUp - q11EdgeS001G039082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((349272799940985806005629739514707362707997486145417617778432398184683717092590839671465028310602353257659028156144534827437801782623631032690286843927164025 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (349272799944418891050770947279907168548232671112274199891136099978884174251924942942342380418959755318510956765541370865337307674428451688561222898898400377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanH0) + ((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G039082E2AtanUp - q11EdgeS001G039082E2AtanDown)) = N3.frac (349272799944418891050770947279907168548232671112274199891136099978884174251924942942342380418959755318510956765541370865337307674428451688561222898898400377) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G039082E2AtanSeries.lo = N3.frac (349272799940963839505939925933284072918458853633165213243883171138221875047735528699289940801881851225519430451064105085756047739992016535386324136407632775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_285b79d96ce661d4
  have hBridge52 : q11EdgeS001G039082E2AtanSeries.hi = N3.frac (349272799944418891050770947279907168548232671112274199891136099978884174251924942942342380418959755318510956765541370865337307674428451688561222898898400377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a53a598ebfa15a89
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (349272799940963839505939925933284072918458853633165213243883171138221875047735528699289940801881851225519430451064105085756047739992016535386324136407632775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (349272799940963839505939925933284072918458853633165213243883171138221875047735528699289940801881851225519430451064105085756047739992016535386324136407632775 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanH0) - ((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanP6) / (13 : Rat))) = q11EdgeS001G039082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (349272799944418891050770947279907168548232671112274199891136099978884174251924942942342380418959755318510956765541370865337307674428451688561222898898400377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (349272799944418891050770947279907168548232671112274199891136099978884174251924942942342380418959755318510956765541370865337307674428451688561222898898400377 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanH0) + ((q11EdgeS001G039082E2AtanDown * q11EdgeS001G039082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G039082E2AtanUp - q11EdgeS001G039082E2AtanDown)) = q11EdgeS001G039082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_70959c51ca9c4c79 : q11EdgeS001G039082E2AtanShifted.lo = N3.frac (607489541159898678374975974754463258830576187431113051592986449278892885772826599004226242594013283074309630787976372070282594595484050801367907898066968493206423494314547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a19812d2f18c644 : q11EdgeS001G039082E2AtanShifted.hi = N3.frac (607489541161546175338658366492962136932474722649190361145373104732584179346413009077724980585470836288200198406102701416383868369433942585646653815449957073691034908505549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanShifted_exact : atanS q11EdgeS001G039082E2AtanReduced = q11EdgeS001G039082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G039082E2AtanReduced q11EdgeS001G039082E2AtanRatio q11EdgeS001G039082E2AtanIndex q11EdgeS001G039082E2AtanSeries q11EdgeS001G039082E2AtanShifted
    q11EdgeS001G039082E2AtanIndex_exact q11EdgeS001G039082E2AtanRatio_exact q11EdgeS001G039082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G039082E2AtanSeries.lo = N3.frac (349272799940963839505939925933284072918458853633165213243883171138221875047735528699289940801881851225519430451064105085756047739992016535386324136407632775) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_285b79d96ce661d4
  have hBridge9 : q11EdgeS001G039082E2AtanSeries.hi = N3.frac (349272799944418891050770947279907168548232671112274199891136099978884174251924942942342380418959755318510956765541370865337307674428451688561222898898400377) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a53a598ebfa15a89
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (349272799940963839505939925933284072918458853633165213243883171138221875047735528699289940801881851225519430451064105085756047739992016535386324136407632775 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (607489541159898678374975974754463258830576187431113051592986449278892885772826599004226242594013283074309630787976372070282594595484050801367907898066968493206423494314547 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G039082E2AtanSeries.lo) = N3.frac (607489541159898678374975974754463258830576187431113051592986449278892885772826599004226242594013283074309630787976372070282594595484050801367907898066968493206423494314547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (349272799944418891050770947279907168548232671112274199891136099978884174251924942942342380418959755318510956765541370865337307674428451688561222898898400377 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (607489541161546175338658366492962136932474722649190361145373104732584179346413009077724980585470836288200198406102701416383868369433942585646653815449957073691034908505549 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G039082E2AtanSeries.hi) = N3.frac (607489541161546175338658366492962136932474722649190361145373104732584179346413009077724980585470836288200198406102701416383868369433942585646653815449957073691034908505549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G039082E2AtanShifted.lo = N3.frac (607489541159898678374975974754463258830576187431113051592986449278892885772826599004226242594013283074309630787976372070282594595484050801367907898066968493206423494314547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_70959c51ca9c4c79
  have hBridge21 : q11EdgeS001G039082E2AtanShifted.hi = N3.frac (607489541161546175338658366492962136932474722649190361145373104732584179346413009077724980585470836288200198406102701416383868369433942585646653815449957073691034908505549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a19812d2f18c644
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (607489541159898678374975974754463258830576187431113051592986449278892885772826599004226242594013283074309630787976372070282594595484050801367907898066968493206423494314547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (607489541159898678374975974754463258830576187431113051592986449278892885772826599004226242594013283074309630787976372070282594595484050801367907898066968493206423494314547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G039082E2AtanSeries.lo) = q11EdgeS001G039082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (607489541161546175338658366492962136932474722649190361145373104732584179346413009077724980585470836288200198406102701416383868369433942585646653815449957073691034908505549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (607489541161546175338658366492962136932474722649190361145373104732584179346413009077724980585470836288200198406102701416383868369433942585646653815449957073691034908505549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G039082E2AtanSeries.hi) = q11EdgeS001G039082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G039082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fd1db535cc41efcc : q11EdgeS001G039082E2AtanPositive.lo = N3.frac (2219826496248182453808432530463263260641918931395234267503037823816319281857774204375473987639613068922575781329963350147364815158365385466978318349908312475074214082234931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbe5f6ef74ed473f : q11EdgeS001G039082E2AtanPositive.hi = N3.frac (2219826496249829950781114548662497106427822845635137700334940997883536567462749460864737517309479348047398777006489359227283330795506557976269893327417607667502623319012813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G039082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G039082E2AtanPositive_exact : atanP q11EdgeS001G039082E2AtanMagnitude = q11EdgeS001G039082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G039082E2AtanMagnitude q11EdgeS001G039082E2AtanReduced q11EdgeS001G039082E2AtanShifted q11EdgeS001G039082E2AtanPositive
    q11EdgeS001G039082E2AtanReduced_exact q11EdgeS001G039082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E2AtanMagnitude = N3.frac (1991928058283667305689) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (1 : Int) * 699038747550000000000 < (1991928058283667305689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1292889310733667305688 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G039082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G039082E2AtanShifted.lo = N3.frac (607489541159898678374975974754463258830576187431113051592986449278892885772826599004226242594013283074309630787976372070282594595484050801367907898066968493206423494314547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_70959c51ca9c4c79
  have hBridge24 : q11EdgeS001G039082E2AtanShifted.hi = N3.frac (607489541161546175338658366492962136932474722649190361145373104732584179346413009077724980585470836288200198406102701416383868369433942585646653815449957073691034908505549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5a19812d2f18c644
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (607489541161546175338658366492962136932474722649190361145373104732584179346413009077724980585470836288200198406102701416383868369433942585646653815449957073691034908505549 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2219826496248182453808432530463263260641918931395234267503037823816319281857774204375473987639613068922575781329963350147364815158365385466978318349908312475074214082234931 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082E2AtanShifted.hi) = N3.frac (2219826496248182453808432530463263260641918931395234267503037823816319281857774204375473987639613068922575781329963350147364815158365385466978318349908312475074214082234931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (607489541159898678374975974754463258830576187431113051592986449278892885772826599004226242594013283074309630787976372070282594595484050801367907898066968493206423494314547 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2219826496249829950781114548662497106427822845635137700334940997883536567462749460864737517309479348047398777006489359227283330795506557976269893327417607667502623319012813 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082E2AtanShifted.lo) = N3.frac (2219826496249829950781114548662497106427822845635137700334940997883536567462749460864737517309479348047398777006489359227283330795506557976269893327417607667502623319012813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G039082E2AtanPositive.lo = N3.frac (2219826496248182453808432530463263260641918931395234267503037823816319281857774204375473987639613068922575781329963350147364815158365385466978318349908312475074214082234931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fd1db535cc41efcc
  have hBridge46 : q11EdgeS001G039082E2AtanPositive.hi = N3.frac (2219826496249829950781114548662497106427822845635137700334940997883536567462749460864737517309479348047398777006489359227283330795506557976269893327417607667502623319012813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbe5f6ef74ed473f
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2219826496248182453808432530463263260641918931395234267503037823816319281857774204375473987639613068922575781329963350147364815158365385466978318349908312475074214082234931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2219826496248182453808432530463263260641918931395234267503037823816319281857774204375473987639613068922575781329963350147364815158365385466978318349908312475074214082234931 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G039082E2AtanShifted.hi) = q11EdgeS001G039082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2219826496249829950781114548662497106427822845635137700334940997883536567462749460864737517309479348047398777006489359227283330795506557976269893327417607667502623319012813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2219826496249829950781114548662497106427822845635137700334940997883536567462749460864737517309479348047398777006489359227283330795506557976269893327417607667502623319012813 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G039082E2AtanShifted.lo) = q11EdgeS001G039082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G039082E2AtanValue_exact : atanI q11EdgeS001G039082E2AtanArgument = q11EdgeS001G039082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G039082E2AtanArgument q11EdgeS001G039082E2AtanMagnitude q11EdgeS001G039082E2AtanPositive q11EdgeS001G039082E2AtanValue
    q11EdgeS001G039082E2AtanMagnitude_exact q11EdgeS001G039082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E2AtanArgument = N3.frac (1991928058283667305689) (699038747550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (699038747550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699038747549999999999 rfl
  have hInt7 : (0 : Int) * 699038747550000000000 ≤ (1991928058283667305689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1991928058283667305689 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G039082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G039082E2AtanPositive.lo = N3.frac (2219826496248182453808432530463263260641918931395234267503037823816319281857774204375473987639613068922575781329963350147364815158365385466978318349908312475074214082234931) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fd1db535cc41efcc
  have hBridge10 : q11EdgeS001G039082E2AtanPositive.hi = N3.frac (2219826496249829950781114548662497106427822845635137700334940997883536567462749460864737517309479348047398777006489359227283330795506557976269893327417607667502623319012813) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbe5f6ef74ed473f
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1356014638451 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2219826496248182453808432530463263260641918931395234267503037823816319281857774204375473987639613068922575781329963350147364815158365385466978318349908312475074214082234931 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 617856316407012080579175745104358558072523724149413515725671137828274949822293260694743888588347199753805806168027330915724040383072159608994042597520551962030907857043456 rfl
  have hInt13 : (2219826496248182453808432530463263260641918931395234267503037823816319281857774204375473987639613068922575781329963350147364815158365385466978318349908312475074214082234931 : Int) * 1099511627776 < ((1356014638451 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1182068975739981456221900059260866097830779998555784890552098145324683385859451921491741723091588747009642566470228814086841771642189162779765521919855448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS001G039082E2AtanPositive.lo) = N3.frac (1356014638451) 1099511627776 := root129_rdn_cert (1356014638451 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1356014638453 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2219826496249829950781114548662497106427822845635137700334940997883536567462749460864737517309479348047398777006489359227283330795506557976269893327417607667502623319012813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 629373102449656578462561996870904643615349207500355412115049988885953800853798653254202733694911917164080029791934387547958577158212925344230225277595942237953751030693887 rfl
  have hInt17 : (2219826496249829950781114548662497106427822845635137700334940997883536567462749460864737517309479348047398777006489359227283330795506557976269893327417607667502623319012813 : Int) * 1099511627776 ≤ (1356014638453 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1170552189697336958338513807494320012287954515204842994162719294267004534827946528932282877985024029599368342846321757454607234867048397044529339239780057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS001G039082E2AtanPositive.hi) = N3.frac (1356014638453) 1099511627776 := root129_rup_cert (1356014638453 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G039082E2AtanValue.lo = N3.frac (1356014638451) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G039082E2AtanValue.hi = N3.frac (1356014638453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1356014638451 : Int) * 1099511627776 = (1356014638451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G039082E2AtanPositive.lo) = q11EdgeS001G039082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1356014638453 : Int) * 1099511627776 = (1356014638453 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G039082E2AtanPositive.hi) = q11EdgeS001G039082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G039082E2 : EV := ⟨⟨((-312721840291 : Rat) / 549755813888), ((-625443680483 : Rat) / 1099511627776)⟩, ⟨((-1904318896581 : Rat) / 2199023255552), ((-1904318896089 : Rat) / 2199023255552)⟩, ⟨((1356014638451 : Rat) / 1099511627776), ((1356014638453 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G039082E2AtU_exact : edge q11EdgeS001G039082E2U q11EdgeS001G039082Y = q11EdgeS001G039082E2 := by
  refine q11Edge082_exact q11EdgeS001G039082E2U q11EdgeS001G039082Y q11EdgeS001G039082E2LogArgument q11EdgeS001G039082E2AtanArgument q11EdgeS001G039082E2LogValue q11EdgeS001G039082E2AtanValue q11EdgeS001G039082E2
    q11EdgeS001G039082E2LogArgument_exact q11EdgeS001G039082E2AtanArgument_exact q11EdgeS001G039082E2LogValue_exact q11EdgeS001G039082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G039082E2U = N3.frac (1991928058283667305689) (5018636378809567805000) := rfl
  have hBridge5 : q11EdgeS001G039082Y = N3.frac (139807749510000000) (1003727275761913561) := rfl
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
  have hInt17 : 0 < (5018636378809567805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5018636378809567804999 rfl
  have hInt18 : (0 : Int) * 5018636378809567805000 ≤ (1991928058283667305689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1991928058283667305689 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G039082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003727275761913561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003727275761913560 rfl
  have hInt22 : (0 : Int) * 1003727275761913561 ≤ (139807749510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139807749510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G039082E2LogValue.lo = N3.frac (-1904318896581) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G039082E2LogValue.hi = N3.frac (-1904318896089) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1904318896581 : Int) * (2199023255552 : Int) = (-1904318896581 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.lo) = N3.frac (-1904318896581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1904318896089 : Int) * (2199023255552 : Int) = (-1904318896089 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.hi) = N3.frac (-1904318896089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G039082E2AtanValue.lo = N3.frac (1356014638451) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G039082E2AtanValue.hi = N3.frac (1356014638453) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1904318896581 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4103342152133 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4103342152133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1991928058283667305689 : Int) * (-4103342152133 : Int) * (11036098108161516100797186703360000 : Int) = (-8173562365571811260329670854384637 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8173562365571811260329670854384637) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (139807749510000000 : Int) * (1356014638451 : Int) * (8621951647001184453747802112 : Int) = (1481104335191020487570390625 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G039082Y * q11EdgeS001G039082E2AtanValue.lo) = N3.frac (1481104335191020487570390625) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8173562365571811260329670854384637 : Int) * 8621951647001184453747802112 + (1481104335191020487570390625 : Int) * 11036098108161516100797186703360000) * (11036098108161516100797186703360000 : Int) = (-6277748816527305036239570854384637 : Int) * 11036098108161516100797186703360000 * 8621951647001184453747802112 := rfl
  have hBridge57 : ((q11EdgeS001G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E2AtanValue.lo)) = N3.frac (-6277748816527305036239570854384637) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1904318896089 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4103342151641 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4103342151641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5018636378809567805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1991928058283667305689 : Int) * (-4103342151641 : Int) * (11036098108161516100797186703360000 : Int) = (-8173562364591782655654106539985649 : Int) * 5018636378809567805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.hi) - (1 : Rat))) = N3.frac (-8173562364591782655654106539985649) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003727275761913561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (139807749510000000 : Int) * (1356014638453 : Int) * (8621951647001184453747802112 : Int) = (1481104335193204983656484375 : Int) * 1003727275761913561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G039082Y * q11EdgeS001G039082E2AtanValue.hi) = N3.frac (1481104335193204983656484375) (8621951647001184453747802112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8621951647001184453747802112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11036098108161516100797186703360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8173562364591782655654106539985649 : Int) * 8621951647001184453747802112 + (1481104335193204983656484375 : Int) * 11036098108161516100797186703360000) * (11036098108161516100797186703360000 : Int) = (-6277748815544480276573806539985649 : Int) * 11036098108161516100797186703360000 * 8621951647001184453747802112 := rfl
  have hBridge77 : ((q11EdgeS001G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E2AtanValue.hi)) = N3.frac (-6277748815544480276573806539985649) (11036098108161516100797186703360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11036098108161516100797186703360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-625443680582 : Int) * 11036098108161516100797186703360000 ≤ (-6277748816527305036239570854384637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3791031465592536052370131478642688 rfl
  have hInt80 : (-6277748816527305036239570854384637 : Int) * 1099511627776 < ((-625443680582 : Int)+1) * 11036098108161516100797186703360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7245066642568980048427055224717311 rfl
  have hBridge81 : (rdn ((q11EdgeS001G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E2AtanValue.lo))) = N3.frac (-625443680582) 1099511627776 := root129_rdn_cert (-625443680582 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11036098108161516100797186703360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-625443680483 : Int)-1) * 11036098108161516100797186703360000 < (-6277748815544480276573806539985649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2880668184424469198249765556453375 rfl
  have hInt84 : (-6277748815544480276573806539985649 : Int) * 1099511627776 ≤ (-625443680483 : Int) * 11036098108161516100797186703360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8155429923737046902547421146906624 rfl
  have hBridge85 : (rup ((q11EdgeS001G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E2AtanValue.hi))) = N3.frac (-625443680483) 1099511627776 := root129_rup_cert (-625443680483 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G039082E2.g.lo = N3.frac (-312721840291) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-625443680582 : Int) * 549755813888 = (-312721840291 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E2AtanValue.lo))) = q11EdgeS001G039082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G039082E2.g.hi = N3.frac (-625443680483) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-625443680483 : Int) * 1099511627776 = (-625443680483 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G039082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G039082Y * q11EdgeS001G039082E2AtanValue.hi))) = q11EdgeS001G039082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G039082E2.l.lo = N3.frac (-1904318896581) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1904318896581 : Int) * 2199023255552 = (-1904318896581 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.lo) = q11EdgeS001G039082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G039082E2.l.hi = N3.frac (-1904318896089) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1904318896089 : Int) * 2199023255552 = (-1904318896089 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G039082E2LogValue.hi) = q11EdgeS001G039082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G039082E2.a.lo = N3.frac (1356014638451) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1356014638451 : Int) * 1099511627776 = (1356014638451 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G039082E2AtanValue.lo = q11EdgeS001G039082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G039082E2.a.hi = N3.frac (1356014638453) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1356014638453 : Int) * 1099511627776 = (1356014638453 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G039082E2AtanValue.hi = q11EdgeS001G039082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G039082E2_exact : edge (q11EdgeS001G039082X - 2) q11EdgeS001G039082Y = q11EdgeS001G039082E2 := by
  rw [q11EdgeS001G039082E2U_exact]
  exact q11EdgeS001G039082E2AtU_exact

end Li2Lean.P0.Q11Data
end
