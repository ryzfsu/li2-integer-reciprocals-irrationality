/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G001.Coordinates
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
def q11EdgeS000G001082E0U : Rat := ((3007999751490713704201 : Rat) / 1250001654522545245000)
def q11EdgeS000G001082E0LogArgument : Rat := ((9048073350570294800469216247392666525048401 : Rat) / 1562504136309100557352723993072110025000000)
def q11EdgeS000G001082E0AtanArgument : Rat := ((3007999751490713704201 : Rat) / 3293266175000000000)
theorem q11EdgeS000G001082E0U_exact : q11EdgeS000G001082X = q11EdgeS000G001082E0U := by
  have hBridge1 : q11EdgeS000G001082X = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082E0U = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007999751490713704201 : Int) * 1250001654522545245000 = (3007999751490713704201 : Int) * 1250001654522545245000 := rfl
  have hBridge6 : q11EdgeS000G001082X = q11EdgeS000G001082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G001082E0LogArgument_exact : q11EdgeS000G001082E0U ^ 2 + q11EdgeS000G001082Y ^ 2 = q11EdgeS000G001082E0LogArgument := by
  have hBridge1 : q11EdgeS000G001082E0U = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hInt2 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007999751490713704201 : Int) * (3007999751490713704201 : Int) * (1562504136309100557352723993072110025000000 : Int) = (9048062504968195401338591247392666525048401 : Int) * 1250001654522545245000 * 1250001654522545245000 := rfl
  have hBridge6 : (q11EdgeS000G001082E0U * q11EdgeS000G001082E0U) = N3.frac (9048062504968195401338591247392666525048401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0U ^ 2) = (q11EdgeS000G001082E0U * q11EdgeS000G001082E0U) := pow_two q11EdgeS000G001082E0U
  have hBridge8 : (q11EdgeS000G001082E0U ^ 2) = N3.frac (9048062504968195401338591247392666525048401) (1562504136309100557352723993072110025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt10 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658653235000000 : Int) * (658653235000000 : Int) * (62500165452364022294108959722884401 : Int) = (433824083975965225000000000000 : Int) * 250000330904509049 * 250000330904509049 := rfl
  have hBridge14 : (q11EdgeS000G001082Y * q11EdgeS000G001082Y) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G001082Y ^ 2) = (q11EdgeS000G001082Y * q11EdgeS000G001082Y) := pow_two q11EdgeS000G001082Y
  have hBridge16 : (q11EdgeS000G001082Y ^ 2) = N3.frac (433824083975965225000000000000) (62500165452364022294108959722884401) := hBridge15.trans hBridge14
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62500165452364022294108959722884401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9048062504968195401338591247392666525048401 : Int) * 62500165452364022294108959722884401 + (433824083975965225000000000000 : Int) * 1562504136309100557352723993072110025000000) * (1562504136309100557352723993072110025000000 : Int) = (9048073350570294800469216247392666525048401 : Int) * 1562504136309100557352723993072110025000000 * 62500165452364022294108959722884401 := rfl
  have hBridge21 : ((q11EdgeS000G001082E0U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = N3.frac (9048073350570294800469216247392666525048401) (1562504136309100557352723993072110025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G001082E0LogArgument = N3.frac (9048073350570294800469216247392666525048401) (1562504136309100557352723993072110025000000) := rfl
  have hInt23 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9048073350570294800469216247392666525048401 : Int) * 1562504136309100557352723993072110025000000 = (9048073350570294800469216247392666525048401 : Int) * 1562504136309100557352723993072110025000000 := rfl
  have hBridge26 : ((q11EdgeS000G001082E0U ^ 2) + (q11EdgeS000G001082Y ^ 2)) = q11EdgeS000G001082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G001082E0AtanArgument_exact : q11EdgeS000G001082E0U / q11EdgeS000G001082Y = q11EdgeS000G001082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G001082E0U = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge2 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
  have hInt3 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (658653235000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007999751490713704201 : Int) * 250000330904509049 * (3293266175000000000 : Int) = (3007999751490713704201 : Int) * 1250001654522545245000 * (658653235000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G001082E0U / q11EdgeS000G001082Y) = N3.frac (3007999751490713704201) (3293266175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G001082E0AtanArgument = N3.frac (3007999751490713704201) (3293266175000000000) := rfl
  have hInt10 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007999751490713704201 : Int) * 3293266175000000000 = (3007999751490713704201 : Int) * 3293266175000000000 := rfl
  have hBridge13 : (q11EdgeS000G001082E0U / q11EdgeS000G001082Y) = q11EdgeS000G001082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G001082E0LogK : Int := 3
def q11EdgeS000G001082E0LogDown : Rat := ((795874841763 : Rat) / 1099511627776)
def q11EdgeS000G001082E0LogUp : Rat := ((198968710441 : Rat) / 274877906944)
def q11EdgeS000G001082E0LogY : Rat := ((-303636786013 : Rat) / 1895386469539)
theorem q11EdgeS000G001082E0LogK_exact : logRed q11EdgeS000G001082E0LogArgument = q11EdgeS000G001082E0LogK := by
  have hBridge1 : q11EdgeS000G001082E0LogArgument = N3.frac (9048073350570294800469216247392666525048401) (1562504136309100557352723993072110025000000) := rfl
  have hInt2 : (1562504136309100557352723993072110025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-731131865011102750282379440526275061488399 : Int) * 9048073350570294800469216247392666525048401 + (4233803027994702264480970441603899250490583 : Int) * 1562504136309100557352723993072110025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G001082E0LogArgument.num = (9048073350570294800469216247392666525048401 : Int) ∧ q11EdgeS000G001082E0LogArgument.den = (1562504136309100557352723993072110025000000 : Nat) := N3.canonical hInt2 (-731131865011102750282379440526275061488399) (4233803027994702264480970441603899250490583) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9048073350570294800469216247392666525048401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9048073350570294800469216247392666525048401 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9048073350570294800469216247392666525048401 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562504136309100557352723993072110025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562504136309100557352723993072110025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562504136309100557352723993072110025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250016545236402229410895972288440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9048073350570294800469216247392666525048401 : Int) * 1 * (6250016545236402229410895972288440100000000 : Int) = (9048073350570294800469216247392666525048401 : Int) * 1562504136309100557352723993072110025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G001082E0LogArgument / pow2z (2 : Int)) = N3.frac (9048073350570294800469216247392666525048401) (6250016545236402229410895972288440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (6250016545236402229410895972288440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250016545236402229410895972288440099999999 rfl
  have hInt41 : (4 : Int) * 6250016545236402229410895972288440100000000 < (9048073350570294800469216247392666525048401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144153870765275483764064853024239175145202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G001082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G001082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G001082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9048073350570294800469216247392666525048401 : Int) - (Nat.log2 1562504136309100557352723993072110025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G001082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G001082E0LogDown_exact : rdn (q11EdgeS000G001082E0LogArgument / pow2z q11EdgeS000G001082E0LogK) = q11EdgeS000G001082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G001082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E0LogArgument = N3.frac (9048073350570294800469216247392666525048401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500033090472804458821791944576880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9048073350570294800469216247392666525048401 : Int) * 1 * (12500033090472804458821791944576880200000000 : Int) = (9048073350570294800469216247392666525048401 : Int) * 1562504136309100557352723993072110025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E0LogArgument / pow2z q11EdgeS000G001082E0LogK) = N3.frac (9048073350570294800469216247392666525048401) (12500033090472804458821791944576880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500033090472804458821791944576880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795874841763 : Int) * 12500033090472804458821791944576880200000000 ≤ (9048073350570294800469216247392666525048401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9884022456462571443424491637905068095986176 rfl
  have hInt18 : (9048073350570294800469216247392666525048401 : Int) * 1099511627776 < ((795874841763 : Int)+1) * 12500033090472804458821791944576880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2616010634010233015397300306671812104013823 rfl
  have hBridge19 : (rdn (q11EdgeS000G001082E0LogArgument / pow2z q11EdgeS000G001082E0LogK)) = N3.frac (795874841763) 1099511627776 := root129_rdn_cert (795874841763 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082E0LogDown = N3.frac (795874841763) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795874841763 : Int) * 1099511627776 = (795874841763 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G001082E0LogArgument / pow2z q11EdgeS000G001082E0LogK)) = q11EdgeS000G001082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082E0LogUp_exact : rup (q11EdgeS000G001082E0LogArgument / pow2z q11EdgeS000G001082E0LogK) = q11EdgeS000G001082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G001082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G001082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E0LogArgument = N3.frac (9048073350570294800469216247392666525048401) (1562504136309100557352723993072110025000000) := rfl
  have hInt10 : (1562504136309100557352723993072110025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500033090472804458821791944576880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9048073350570294800469216247392666525048401 : Int) * 1 * (12500033090472804458821791944576880200000000 : Int) = (9048073350570294800469216247392666525048401 : Int) * 1562504136309100557352723993072110025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E0LogArgument / pow2z q11EdgeS000G001082E0LogK) = N3.frac (9048073350570294800469216247392666525048401) (12500033090472804458821791944576880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500033090472804458821791944576880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795874841764 : Int)-1) * 12500033090472804458821791944576880200000000 < (9048073350570294800469216247392666525048401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9884022456462571443424491637905068095986175 rfl
  have hInt18 : (9048073350570294800469216247392666525048401 : Int) * 1099511627776 ≤ (795874841764 : Int) * 12500033090472804458821791944576880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2616010634010233015397300306671812104013824 rfl
  have hBridge19 : (rup (q11EdgeS000G001082E0LogArgument / pow2z q11EdgeS000G001082E0LogK)) = N3.frac (795874841764) 1099511627776 := root129_rup_cert (795874841764 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G001082E0LogUp = N3.frac (198968710441) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795874841764 : Int) * 274877906944 = (198968710441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G001082E0LogArgument / pow2z q11EdgeS000G001082E0LogK)) = q11EdgeS000G001082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G001082E0LogY_exact : logCoordinate q11EdgeS000G001082E0LogDown = q11EdgeS000G001082E0LogY := by
  have hBridge1 : q11EdgeS000G001082E0LogDown = N3.frac (795874841763) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795874841763 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303636786013 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G001082E0LogDown - (1 : Rat)) = N3.frac (-303636786013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795874841763 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895386469539 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G001082E0LogDown + (1 : Rat)) = N3.frac (1895386469539) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303636786013 : Int) * 1099511627776 * (1895386469539 : Int) = (-303636786013 : Int) * 1099511627776 * (1895386469539 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G001082E0LogDown - (1 : Rat)) / (q11EdgeS000G001082E0LogDown + (1 : Rat))) = N3.frac (-303636786013) (1895386469539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G001082E0LogDown = ((q11EdgeS000G001082E0LogDown - (1 : Rat)) / (q11EdgeS000G001082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G001082E0LogDown = N3.frac (-303636786013) (1895386469539) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt23 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303636786013 : Int) * 1895386469539 = (-303636786013 : Int) * 1895386469539 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G001082E0LogDown = q11EdgeS000G001082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G001082E0LogH0 : Rat := ((190127720238966331024450275537476248827561540795406484920798587696914771267613445129404545406403328990442793494957134055870308 : Rat) / 188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315)
def q11EdgeS000G001082E0LogH1 : Rat := ((17763599841045255615398059014795664231602527746239662199505354157494594081782235816332532846534035497 : Rat) / 52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515)
def q11EdgeS000G001082E0LogH2 : Rat := ((2975606131710933429238031113601898930479856861231829885028556084614368609568 : Rat) / 14604853668941840980349035425906701697166314131506229876253525618094899179715)
def q11EdgeS000G001082E0LogH3 : Rat := ((118521007500954721426753625210558737365256889614525 : Rat) / 813076957868607883984590350271687787596214256412783)
def q11EdgeS000G001082E0LogH4 : Rat := ((3667922385309945408683932 : Rat) / 32332408820203631173852689)
def q11EdgeS000G001082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082E0LogP1 : Rat := ((92195297820304352436169 : Rat) / 3592489868911514574872521)
def q11EdgeS000G001082E0LogP2 : Rat := ((8499972940174616479389779620108562005219396561 : Rat) / 12905983458231871174358576988439488692003400895441)
def q11EdgeS000G001082E0LogP3 : Rat := ((783657536683926796593333346157832868209038728568622712056672450614809 : Rat) / 46364614822037590413806461669545084752908933750813428178582621009825076761)
def q11EdgeS000G001082E0LogP4 : Rat := ((72249539983700714299412879881846995144204576605719274894266551963329029926152664460978626721 : Rat) / 166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481)
def q11EdgeS000G001082E0LogP5 : Rat := ((6661067856177274624087231996799981893070451089022744240543023615016215857673828326975798328791314320500376430271849 : Rat) / 598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601)
def q11EdgeS000G001082E0LogP6 : Rat := ((614119134801520072913165471251783510348431593295566318259045612012772128104332817491808666279881270129434411777673288542703965002090106481 : Rat) / 2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121)
theorem q11EdgeS000G001082E0LogH6_exact : hsum (q11EdgeS000G001082E0LogY ^ 2) 6 0 = q11EdgeS000G001082E0LogH6 := by
  have hBridge1 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt2 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge6 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge8 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G001082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G001082E0LogH5_exact : hsum (q11EdgeS000G001082E0LogY ^ 2) 5 1 = q11EdgeS000G001082E0LogH5 := by
  have hBridge1 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt2 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge6 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge8 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92195297820304352436169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592489868911514574872521 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH6)) = q11EdgeS000G001082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 5 0 q11EdgeS000G001082E0LogH6 q11EdgeS000G001082E0LogH5 q11EdgeS000G001082E0LogH6_exact hBridge32
theorem q11EdgeS000G001082E0LogH4_exact : hsum (q11EdgeS000G001082E0LogY ^ 2) 4 2 = q11EdgeS000G001082E0LogH4 := by
  have hBridge1 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt2 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge6 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge8 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E0LogH4 = N3.frac (3667922385309945408683932) (32332408820203631173852689) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92195297820304352436169 : Int) * (1 : Int) * (3592489868911514574872521 : Int) = (8381390710936759312379 : Int) * 3592489868911514574872521 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH5) = N3.frac (8381390710936759312379) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32332408820203631173852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3592489868911514574872521 + (8381390710936759312379 : Int) * 9) * (32332408820203631173852689 : Int) = (3667922385309945408683932 : Int) * 9 * 3592489868911514574872521 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH5)) = N3.frac (3667922385309945408683932) (32332408820203631173852689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32332408820203631173852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32332408820203631173852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3667922385309945408683932 : Int) * 32332408820203631173852689 = (3667922385309945408683932 : Int) * 32332408820203631173852689 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH5)) = q11EdgeS000G001082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 4 1 q11EdgeS000G001082E0LogH5 q11EdgeS000G001082E0LogH4 q11EdgeS000G001082E0LogH5_exact hBridge32
theorem q11EdgeS000G001082E0LogH3_exact : hsum (q11EdgeS000G001082E0LogY ^ 2) 3 3 = q11EdgeS000G001082E0LogH3 := by
  have hBridge1 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt2 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge6 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge8 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E0LogH3 = N3.frac (118521007500954721426753625210558737365256889614525) (813076957868607883984590350271687787596214256412783) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E0LogH4 = N3.frac (3667922385309945408683932) (32332408820203631173852689) := rfl
  have hInt19 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32332408820203631173852689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116153851124086840569227192895955398228030608058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92195297820304352436169 : Int) * (3667922385309945408683932 : Int) * (116153851124086840569227192895955398228030608058969 : Int) = (338165196695411551075204616371905591032325936508 : Int) * 3592489868911514574872521 * 32332408820203631173852689 := rfl
  have hBridge23 : ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH4) = N3.frac (338165196695411551075204616371905591032325936508) (116153851124086840569227192895955398228030608058969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116153851124086840569227192895955398228030608058969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (813076957868607883984590350271687787596214256412783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116153851124086840569227192895955398228030608058969 + (338165196695411551075204616371905591032325936508 : Int) * 7) * (813076957868607883984590350271687787596214256412783 : Int) = (118521007500954721426753625210558737365256889614525 : Int) * 7 * 116153851124086840569227192895955398228030608058969 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH4)) = N3.frac (118521007500954721426753625210558737365256889614525) (813076957868607883984590350271687787596214256412783) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (813076957868607883984590350271687787596214256412783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (813076957868607883984590350271687787596214256412783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118521007500954721426753625210558737365256889614525 : Int) * 813076957868607883984590350271687787596214256412783 = (118521007500954721426753625210558737365256889614525 : Int) * 813076957868607883984590350271687787596214256412783 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH4)) = q11EdgeS000G001082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 3 2 q11EdgeS000G001082E0LogH4 q11EdgeS000G001082E0LogH3 q11EdgeS000G001082E0LogH4_exact hBridge32
theorem q11EdgeS000G001082E0LogH2_exact : hsum (q11EdgeS000G001082E0LogY ^ 2) 2 4 = q11EdgeS000G001082E0LogH2 := by
  have hBridge1 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt2 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge6 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge8 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E0LogH2 = N3.frac (2975606131710933429238031113601898930479856861231829885028556084614368609568) (14604853668941840980349035425906701697166314131506229876253525618094899179715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E0LogH3 = N3.frac (118521007500954721426753625210558737365256889614525) (813076957868607883984590350271687787596214256412783) := rfl
  have hInt19 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (813076957868607883984590350271687787596214256412783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2920970733788368196069807085181340339433262826301245975250705123618979835943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92195297820304352436169 : Int) * (118521007500954721426753625210558737365256889614525 : Int) * (2920970733788368196069807085181340339433262826301245975250705123618979835943 : Int) = (10927079584513046633644805684111718209318806986116781955570192199077754725 : Int) * 3592489868911514574872521 * 813076957868607883984590350271687787596214256412783 := rfl
  have hBridge23 : ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH3) = N3.frac (10927079584513046633644805684111718209318806986116781955570192199077754725) (2920970733788368196069807085181340339433262826301245975250705123618979835943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2920970733788368196069807085181340339433262826301245975250705123618979835943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14604853668941840980349035425906701697166314131506229876253525618094899179715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2920970733788368196069807085181340339433262826301245975250705123618979835943 + (10927079584513046633644805684111718209318806986116781955570192199077754725 : Int) * 5) * (14604853668941840980349035425906701697166314131506229876253525618094899179715 : Int) = (2975606131710933429238031113601898930479856861231829885028556084614368609568 : Int) * 5 * 2920970733788368196069807085181340339433262826301245975250705123618979835943 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH3)) = N3.frac (2975606131710933429238031113601898930479856861231829885028556084614368609568) (14604853668941840980349035425906701697166314131506229876253525618094899179715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14604853668941840980349035425906701697166314131506229876253525618094899179715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14604853668941840980349035425906701697166314131506229876253525618094899179715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2975606131710933429238031113601898930479856861231829885028556084614368609568 : Int) * 14604853668941840980349035425906701697166314131506229876253525618094899179715 = (2975606131710933429238031113601898930479856861231829885028556084614368609568 : Int) * 14604853668941840980349035425906701697166314131506229876253525618094899179715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH3)) = q11EdgeS000G001082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 2 3 q11EdgeS000G001082E0LogH3 q11EdgeS000G001082E0LogH2 q11EdgeS000G001082E0LogH3_exact hBridge32
theorem q11EdgeS000G001082E0LogH1_exact : hsum (q11EdgeS000G001082E0LogY ^ 2) 1 5 = q11EdgeS000G001082E0LogH1 := by
  have hBridge1 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt2 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge6 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge8 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E0LogH1 = N3.frac (17763599841045255615398059014795664231602527746239662199505354157494594081782235816332532846534035497) (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E0LogH2 = N3.frac (2975606131710933429238031113601898930479856861231829885028556084614368609568) (14604853668941840980349035425906701697166314131506229876253525618094899179715) := rfl
  have hInt19 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14604853668941840980349035425906701697166314131506229876253525618094899179715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92195297820304352436169 : Int) * (2975606131710933429238031113601898930479856861231829885028556084614368609568 : Int) * (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 : Int) = (274336893509013286634059811062234900955939636764155028317682404621389054034865892726983782002664992 : Int) * 3592489868911514574872521 * 14604853668941840980349035425906701697166314131506229876253525618094899179715 := rfl
  have hBridge23 : ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH2) = N3.frac (274336893509013286634059811062234900955939636764155028317682404621389054034865892726983782002664992) (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 + (274336893509013286634059811062234900955939636764155028317682404621389054034865892726983782002664992 : Int) * 3) * (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 : Int) = (17763599841045255615398059014795664231602527746239662199505354157494594081782235816332532846534035497 : Int) * 3 * 52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH2)) = N3.frac (17763599841045255615398059014795664231602527746239662199505354157494594081782235816332532846534035497) (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17763599841045255615398059014795664231602527746239662199505354157494594081782235816332532846534035497 : Int) * 52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 = (17763599841045255615398059014795664231602527746239662199505354157494594081782235816332532846534035497 : Int) * 52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH2)) = q11EdgeS000G001082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 1 4 q11EdgeS000G001082E0LogH2 q11EdgeS000G001082E0LogH1 q11EdgeS000G001082E0LogH2_exact hBridge32
theorem q11EdgeS000G001082E0LogH0_exact : hsum (q11EdgeS000G001082E0LogY ^ 2) 0 6 = q11EdgeS000G001082E0LogH0 := by
  have hBridge1 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt2 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge6 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge8 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G001082E0LogH0 = N3.frac (190127720238966331024450275537476248827561540795406484920798587696914771267613445129404545406403328990442793494957134055870308) (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G001082E0LogH1 = N3.frac (17763599841045255615398059014795664231602527746239662199505354157494594081782235816332532846534035497) (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515) := rfl
  have hInt19 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92195297820304352436169 : Int) * (17763599841045255615398059014795664231602527746239662199505354157494594081782235816332532846534035497 : Int) * (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 : Int) = (1637720377705878396446404813424947776847143593854005806338058841454140361854515279690486879033186210223219562451486672690993 : Int) * 3592489868911514574872521 * 52467788842608726986291997611200287991939764328426521513563015258619615083242109770816647193594111515 := rfl
  have hBridge23 : ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH1) = N3.frac (1637720377705878396446404813424947776847143593854005806338058841454140361854515279690486879033186210223219562451486672690993) (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 + (1637720377705878396446404813424947776847143593854005806338058841454140361854515279690486879033186210223219562451486672690993 : Int) * 1) * (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 : Int) = (190127720238966331024450275537476248827561540795406484920798587696914771267613445129404545406403328990442793494957134055870308 : Int) * 1 * 188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH1)) = N3.frac (190127720238966331024450275537476248827561540795406484920798587696914771267613445129404545406403328990442793494957134055870308) (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (190127720238966331024450275537476248827561540795406484920798587696914771267613445129404545406403328990442793494957134055870308 : Int) * 188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 = (190127720238966331024450275537476248827561540795406484920798587696914771267613445129404545406403328990442793494957134055870308 : Int) * 188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G001082E0LogY ^ 2) * q11EdgeS000G001082E0LogH1)) = q11EdgeS000G001082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 0 5 q11EdgeS000G001082E0LogH1 q11EdgeS000G001082E0LogH0 q11EdgeS000G001082E0LogH1_exact hBridge32
theorem q11EdgeS000G001082E0LogP0_exact : (q11EdgeS000G001082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G001082E0LogP0 := by
  have hBridge1 : q11EdgeS000G001082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G001082E0LogP1_exact : (q11EdgeS000G001082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G001082E0LogP1 := by
  have hBridge1 : q11EdgeS000G001082E0LogP1 = N3.frac (92195297820304352436169) (3592489868911514574872521) := rfl
  have hBridge2 : q11EdgeS000G001082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt4 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge8 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge10 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92195297820304352436169 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1 * 3592489868911514574872521 := rfl
  have hBridge15 : (q11EdgeS000G001082E0LogP0 * (q11EdgeS000G001082E0LogY ^ 2)) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92195297820304352436169 : Int) * 3592489868911514574872521 = (92195297820304352436169 : Int) * 3592489868911514574872521 := rfl
  have hBridge19 : (q11EdgeS000G001082E0LogP0 * (q11EdgeS000G001082E0LogY ^ 2)) = q11EdgeS000G001082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 0 q11EdgeS000G001082E0LogP0 q11EdgeS000G001082E0LogP1 q11EdgeS000G001082E0LogP0_exact hBridge19
theorem q11EdgeS000G001082E0LogP2_exact : (q11EdgeS000G001082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G001082E0LogP2 := by
  have hBridge1 : q11EdgeS000G001082E0LogP2 = N3.frac (8499972940174616479389779620108562005219396561) (12905983458231871174358576988439488692003400895441) := rfl
  have hBridge2 : q11EdgeS000G001082E0LogP1 = N3.frac (92195297820304352436169) (3592489868911514574872521) := rfl
  have hBridge3 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt4 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge8 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge10 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge9.trans hBridge8
  have hInt11 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12905983458231871174358576988439488692003400895441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92195297820304352436169 : Int) * (92195297820304352436169 : Int) * (12905983458231871174358576988439488692003400895441 : Int) = (8499972940174616479389779620108562005219396561 : Int) * 3592489868911514574872521 * 3592489868911514574872521 := rfl
  have hBridge15 : (q11EdgeS000G001082E0LogP1 * (q11EdgeS000G001082E0LogY ^ 2)) = N3.frac (8499972940174616479389779620108562005219396561) (12905983458231871174358576988439488692003400895441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12905983458231871174358576988439488692003400895441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12905983458231871174358576988439488692003400895441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8499972940174616479389779620108562005219396561 : Int) * 12905983458231871174358576988439488692003400895441 = (8499972940174616479389779620108562005219396561 : Int) * 12905983458231871174358576988439488692003400895441 := rfl
  have hBridge19 : (q11EdgeS000G001082E0LogP1 * (q11EdgeS000G001082E0LogY ^ 2)) = q11EdgeS000G001082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 1 q11EdgeS000G001082E0LogP1 q11EdgeS000G001082E0LogP2 q11EdgeS000G001082E0LogP1_exact hBridge19
theorem q11EdgeS000G001082E0LogP3_exact : (q11EdgeS000G001082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G001082E0LogP3 := by
  have hBridge1 : q11EdgeS000G001082E0LogP3 = N3.frac (783657536683926796593333346157832868209038728568622712056672450614809) (46364614822037590413806461669545084752908933750813428178582621009825076761) := rfl
  have hBridge2 : q11EdgeS000G001082E0LogP2 = N3.frac (8499972940174616479389779620108562005219396561) (12905983458231871174358576988439488692003400895441) := rfl
  have hBridge3 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt4 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge8 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge10 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge9.trans hBridge8
  have hInt11 : (12905983458231871174358576988439488692003400895441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46364614822037590413806461669545084752908933750813428178582621009825076761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8499972940174616479389779620108562005219396561 : Int) * (92195297820304352436169 : Int) * (46364614822037590413806461669545084752908933750813428178582621009825076761 : Int) = (783657536683926796593333346157832868209038728568622712056672450614809 : Int) * 12905983458231871174358576988439488692003400895441 * 3592489868911514574872521 := rfl
  have hBridge15 : (q11EdgeS000G001082E0LogP2 * (q11EdgeS000G001082E0LogY ^ 2)) = N3.frac (783657536683926796593333346157832868209038728568622712056672450614809) (46364614822037590413806461669545084752908933750813428178582621009825076761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46364614822037590413806461669545084752908933750813428178582621009825076761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46364614822037590413806461669545084752908933750813428178582621009825076761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (783657536683926796593333346157832868209038728568622712056672450614809 : Int) * 46364614822037590413806461669545084752908933750813428178582621009825076761 = (783657536683926796593333346157832868209038728568622712056672450614809 : Int) * 46364614822037590413806461669545084752908933750813428178582621009825076761 := rfl
  have hBridge19 : (q11EdgeS000G001082E0LogP2 * (q11EdgeS000G001082E0LogY ^ 2)) = q11EdgeS000G001082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 2 q11EdgeS000G001082E0LogP2 q11EdgeS000G001082E0LogP3 q11EdgeS000G001082E0LogP2_exact hBridge19
theorem q11EdgeS000G001082E0LogP4_exact : (q11EdgeS000G001082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G001082E0LogP4 := by
  have hBridge1 : q11EdgeS000G001082E0LogP4 = N3.frac (72249539983700714299412879881846995144204576605719274894266551963329029926152664460978626721) (166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481) := rfl
  have hBridge2 : q11EdgeS000G001082E0LogP3 = N3.frac (783657536683926796593333346157832868209038728568622712056672450614809) (46364614822037590413806461669545084752908933750813428178582621009825076761) := rfl
  have hBridge3 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt4 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge8 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge10 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge9.trans hBridge8
  have hInt11 : (46364614822037590413806461669545084752908933750813428178582621009825076761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (783657536683926796593333346157832868209038728568622712056672450614809 : Int) * (92195297820304352436169 : Int) * (166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481 : Int) = (72249539983700714299412879881846995144204576605719274894266551963329029926152664460978626721 : Int) * 46364614822037590413806461669545084752908933750813428178582621009825076761 * 3592489868911514574872521 := rfl
  have hBridge15 : (q11EdgeS000G001082E0LogP3 * (q11EdgeS000G001082E0LogY ^ 2)) = N3.frac (72249539983700714299412879881846995144204576605719274894266551963329029926152664460978626721) (166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72249539983700714299412879881846995144204576605719274894266551963329029926152664460978626721 : Int) * 166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481 = (72249539983700714299412879881846995144204576605719274894266551963329029926152664460978626721 : Int) * 166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481 := rfl
  have hBridge19 : (q11EdgeS000G001082E0LogP3 * (q11EdgeS000G001082E0LogY ^ 2)) = q11EdgeS000G001082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 3 q11EdgeS000G001082E0LogP3 q11EdgeS000G001082E0LogP4 q11EdgeS000G001082E0LogP3_exact hBridge19
theorem q11EdgeS000G001082E0LogP5_exact : (q11EdgeS000G001082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G001082E0LogP5 := by
  have hBridge1 : q11EdgeS000G001082E0LogP5 = N3.frac (6661067856177274624087231996799981893070451089022744240543023615016215857673828326975798328791314320500376430271849) (598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601) := rfl
  have hBridge2 : q11EdgeS000G001082E0LogP4 = N3.frac (72249539983700714299412879881846995144204576605719274894266551963329029926152664460978626721) (166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481) := rfl
  have hBridge3 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt4 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge8 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge10 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge9.trans hBridge8
  have hInt11 : (166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72249539983700714299412879881846995144204576605719274894266551963329029926152664460978626721 : Int) * (92195297820304352436169 : Int) * (598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601 : Int) = (6661067856177274624087231996799981893070451089022744240543023615016215857673828326975798328791314320500376430271849 : Int) * 166564409024154688845371420987937422196634172471195306392263540503554333597593999272433800614584481 * 3592489868911514574872521 := rfl
  have hBridge15 : (q11EdgeS000G001082E0LogP4 * (q11EdgeS000G001082E0LogY ^ 2)) = N3.frac (6661067856177274624087231996799981893070451089022744240543023615016215857673828326975798328791314320500376430271849) (598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6661067856177274624087231996799981893070451089022744240543023615016215857673828326975798328791314320500376430271849 : Int) * 598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601 = (6661067856177274624087231996799981893070451089022744240543023615016215857673828326975798328791314320500376430271849 : Int) * 598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601 := rfl
  have hBridge19 : (q11EdgeS000G001082E0LogP4 * (q11EdgeS000G001082E0LogY ^ 2)) = q11EdgeS000G001082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 4 q11EdgeS000G001082E0LogP4 q11EdgeS000G001082E0LogP5 q11EdgeS000G001082E0LogP4_exact hBridge19
theorem q11EdgeS000G001082E0LogP6_exact : (q11EdgeS000G001082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G001082E0LogP6 := by
  have hBridge1 : q11EdgeS000G001082E0LogP6 = N3.frac (614119134801520072913165471251783510348431593295566318259045612012772128104332817491808666279881270129434411777673288542703965002090106481) (2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121) := rfl
  have hBridge2 : q11EdgeS000G001082E0LogP5 = N3.frac (6661067856177274624087231996799981893070451089022744240543023615016215857673828326975798328791314320500376430271849) (598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601) := rfl
  have hBridge3 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hInt4 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge8 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge10 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge9.trans hBridge8
  have hInt11 : (598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6661067856177274624087231996799981893070451089022744240543023615016215857673828326975798328791314320500376430271849 : Int) * (92195297820304352436169 : Int) * (2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121 : Int) = (614119134801520072913165471251783510348431593295566318259045612012772128104332817491808666279881270129434411777673288542703965002090106481 : Int) * 598380951940509373422234510235083495399093324449372949569715964620509939383361682062584312785302040572125631531763959946601 * 3592489868911514574872521 := rfl
  have hBridge15 : (q11EdgeS000G001082E0LogP5 * (q11EdgeS000G001082E0LogY ^ 2)) = N3.frac (614119134801520072913165471251783510348431593295566318259045612012772128104332817491808666279881270129434411777673288542703965002090106481) (2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (614119134801520072913165471251783510348431593295566318259045612012772128104332817491808666279881270129434411777673288542703965002090106481 : Int) * 2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121 = (614119134801520072913165471251783510348431593295566318259045612012772128104332817491808666279881270129434411777673288542703965002090106481 : Int) * 2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121 := rfl
  have hBridge19 : (q11EdgeS000G001082E0LogP5 * (q11EdgeS000G001082E0LogY ^ 2)) = q11EdgeS000G001082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0LogY ^ 2) 5 q11EdgeS000G001082E0LogP5 q11EdgeS000G001082E0LogP6 q11EdgeS000G001082E0LogP5_exact hBridge19
def q11EdgeS000G001082E0LogPositive : QI := ⟨((1931030595597 : Rat) / 1099511627776), ((965515297903 : Rat) / 549755813888)⟩
theorem q11EdgeS000G001082E0LogPositive_exact : logPos q11EdgeS000G001082E0LogArgument q11EdgeS000G001082E0LogK = q11EdgeS000G001082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G001082E0LogArgument q11EdgeS000G001082E0LogK q11EdgeS000G001082E0LogDown q11EdgeS000G001082E0LogUp q11EdgeS000G001082E0LogY q11EdgeS000G001082E0LogH0 q11EdgeS000G001082E0LogP6 q11EdgeS000G001082E0LogPositive
    q11EdgeS000G001082E0LogDown_exact q11EdgeS000G001082E0LogUp_exact q11EdgeS000G001082E0LogY_exact q11EdgeS000G001082E0LogH0_exact q11EdgeS000G001082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E0LogDown = N3.frac (795874841763) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G001082E0LogUp = N3.frac (198968710441) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G001082E0LogY = N3.frac (-303636786013) (1895386469539) := rfl
  have hBridge7 : q11EdgeS000G001082E0LogH0 = N3.frac (190127720238966331024450275537476248827561540795406484920798587696914771267613445129404545406403328990442793494957134055870308) (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315) := rfl
  have hBridge8 : q11EdgeS000G001082E0LogP6 = N3.frac (614119134801520072913165471251783510348431593295566318259045612012772128104332817491808666279881270129434411777673288542703965002090106481) (2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795874841763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795874841762 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G001082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895386469539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895386469538 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303636786013 : Int) * 1 < (0 : Int) * 1895386469539 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303636786012 rfl
  have hBridge16 : q11EdgeS000G001082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G001082E0LogY) = N3.frac (303636786013) (1895386469539) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303636786013) (1895386469539))
  have hInt18 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303636786013 : Int) * (190127720238966331024450275537476248827561540795406484920798587696914771267613445129404545406403328990442793494957134055870308 : Int) * (357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785 : Int) = (-57729769905338549077582731384331564327324245699083408675249032025600724903683184395958725047673629724641917810546247707930047496676402004 : Int) * 1895386469539 * 188489999861260452628003870724051301050714397201552479114460528855460630905758929849714058527370142780219573932505647383179315 := rfl
  have hBridge22 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0) = N3.frac (-57729769905338549077582731384331564327324245699083408675249032025600724903683184395958725047673629724641917810546247707930047496676402004) (357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-57729769905338549077582731384331564327324245699083408675249032025600724903683184395958725047673629724641917810546247707930047496676402004 : Int) * (357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785 : Int) = (-115459539810677098155165462768663128654648491398166817350498064051201449807366368791917450095347259449283835621092495415860094993352804008 : Int) * 1 * 357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0)) = N3.frac (-115459539810677098155165462768663128654648491398166817350498064051201449807366368791917450095347259449283835621092495415860094993352804008) (357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4074469661769604581801905696288524203006285835465633519165726746427802245556756471863117689049982735566326124386670446725591685670693292720152779007336755103219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303636786013 : Int) * (614119134801520072913165471251783510348431593295566318259045612012772128104332817491808666279881270129434411777673288542703965002090106481 : Int) * (4074469661769604581801905696288524203006285835465633519165726746427802245556756471863117689049982735566326124386670446725591685670693292720152779007336755103219 : Int) = (186469160320217851606258981724938092976268694763654515638872087196328712884145927042893691383563237985337725301655911244267008433746274759315781450253 : Int) * 1895386469539 * 2149677507595907821798273785365539946088039633738769798393305837773082888351602342815714184710850539477591724650139679317910335107673295359542251121 := rfl
  have hBridge32 : ((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) = N3.frac (186469160320217851606258981724938092976268694763654515638872087196328712884145927042893691383563237985337725301655911244267008433746274759315781450253) (4074469661769604581801905696288524203006285835465633519165726746427802245556756471863117689049982735566326124386670446725591685670693292720152779007336755103219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895386469539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303636786013 : Int) * (-303636786013 : Int) * (3592489868911514574872521 : Int) = (92195297820304352436169 : Int) * 1895386469539 * 1895386469539 := rfl
  have hBridge37 : (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) = N3.frac (92195297820304352436169) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G001082E0LogY ^ 2) = (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogY) := pow_two q11EdgeS000G001082E0LogY
  have hBridge39 : (q11EdgeS000G001082E0LogY ^ 2) = N3.frac (92195297820304352436169) (3592489868911514574872521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3592489868911514574872521 - (92195297820304352436169 : Int) * 1) * (3592489868911514574872521 : Int) = (3500294571091210222436352 : Int) * 1 * 3592489868911514574872521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2)) = N3.frac (3500294571091210222436352) (3592489868911514574872521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4074469661769604581801905696288524203006285835465633519165726746427802245556756471863117689049982735566326124386670446725591685670693292720152779007336755103219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3592489868911514574872521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3969905151462311667190124231061706668894991217698001992167408485652233459153840593350630415762998324642955754057552893875792323153521802207152439565304650006528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3500294571091210222436352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186469160320217851606258981724938092976268694763654515638872087196328712884145927042893691383563237985337725301655911244267008433746274759315781450253 : Int) * 3592489868911514574872521 * (3969905151462311667190124231061706668894991217698001992167408485652233459153840593350630415762998324642955754057552893875792323153521802207152439565304650006528 : Int) = (186469160320217851606258981724938092976268694763654515638872087196328712884145927042893691383563237985337725301655911244267008433746274759315781450253 : Int) * 4074469661769604581801905696288524203006285835465633519165726746427802245556756471863117689049982735566326124386670446725591685670693292720152779007336755103219 * (3500294571091210222436352 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2))) = N3.frac (186469160320217851606258981724938092976268694763654515638872087196328712884145927042893691383563237985337725301655911244267008433746274759315781450253) (3969905151462311667190124231061706668894991217698001992167408485652233459153840593350630415762998324642955754057552893875792323153521802207152439565304650006528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3969905151462311667190124231061706668894991217698001992167408485652233459153840593350630415762998324642955754057552893875792323153521802207152439565304650006528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1984952575731155833595062115530853334447495608849000996083704242826116729576920296675315207881499162321477877028776446937896161576760901103576219782652325003264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186469160320217851606258981724938092976268694763654515638872087196328712884145927042893691383563237985337725301655911244267008433746274759315781450253 : Int) * (1984952575731155833595062115530853334447495608849000996083704242826116729576920296675315207881499162321477877028776446937896161576760901103576219782652325003264 : Int) = (186469160320217851606258981724938092976268694763654515638872087196328712884145927042893691383563237985337725301655911244267008433746274759315781450253 : Int) * 1 * 3969905151462311667190124231061706668894991217698001992167408485652233459153840593350630415762998324642955754057552893875792323153521802207152439565304650006528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2)))) = N3.frac (186469160320217851606258981724938092976268694763654515638872087196328712884145927042893691383563237985337725301655911244267008433746274759315781450253) (1984952575731155833595062115530853334447495608849000996083704242826116729576920296675315207881499162321477877028776446937896161576760901103576219782652325003264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G001082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G001082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G001082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G001082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((198968710441 : Int) * 1099511627776 - (795874841763 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G001082E0LogUp - q11EdgeS000G001082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795874841763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795874841763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795874841763 : Int) = (1 : Int) * 1099511627776 * (795874841763 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G001082E0LogUp - q11EdgeS000G001082E0LogDown) / q11EdgeS000G001082E0LogDown) = N3.frac (1) (795874841763) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1984952575731155833595062115530853334447495608849000996083704242826116729576920296675315207881499162321477877028776446937896161576760901103576219782652325003264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-115459539810677098155165462768663128654648491398166817350498064051201449807366368791917450095347259449283835621092495415860094993352804008 : Int) * 1984952575731155833595062115530853334447495608849000996083704242826116729576920296675315207881499162321477877028776446937896161576760901103576219782652325003264 - (186469160320217851606258981724938092976268694763654515638872087196328712884145927042893691383563237985337725301655911244267008433746274759315781450253 : Int) * 357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785) * (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 : Int) = (-67357066749579679302804621442719057014086150924538255262084064486510897173157570075977668674186510394277134579799164246040992752502475069179295935800099137359701 : Int) * 357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785 * 1984952575731155833595062115530853334447495608849000996083704242826116729576920296675315207881499162321477877028776446937896161576760901103576219782652325003264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2))))) = N3.frac (-67357066749579679302804621442719057014086150924538255262084064486510897173157570075977668674186510394277134579799164246040992752502475069179295935800099137359701) (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G001082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-67357066749579679302804621442719057014086150924538255262084064486510897173157570075977668674186510394277134579799164246040992752502475069179295935800099137359701 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720) * (19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000 : Int) = (34908312024650068000882491913503755437651339818001428855930769620608486537195715648079289738071225570708787134609775561781938488039283360661135824325528176710859325184654082747 : Int) * 208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2))))) + ((q11EdgeS000G001082E0LogK : Rat) * L2.lo)) = N3.frac (34908312024650068000882491913503755437651339818001428855930769620608486537195715648079289738071225570708787134609775561781938488039283360661135824325528176710859325184654082747) (19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1984952575731155833595062115530853334447495608849000996083704242826116729576920296675315207881499162321477877028776446937896161576760901103576219782652325003264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-115459539810677098155165462768663128654648491398166817350498064051201449807366368791917450095347259449283835621092495415860094993352804008 : Int) * 1984952575731155833595062115530853334447495608849000996083704242826116729576920296675315207881499162321477877028776446937896161576760901103576219782652325003264 + (186469160320217851606258981724938092976268694763654515638872087196328712884145927042893691383563237985337725301655911244267008433746274759315781450253 : Int) * 357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785) * (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 : Int) = (-67357066710421155635558872605404670851849151399521829361716616202347758861928540370307023995178835203728854602878241932693251391206403298092578236343785032806571 : Int) * 357261395380441049121153411016486155193633202505649094798590374869918361634071969871272293240847312326478728239154673665783875791222385785 * 1984952575731155833595062115530853334447495608849000996083704242826116729576920296675315207881499162321477877028776446937896161576760901103576219782652325003264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2))))) = N3.frac (-67357066710421155635558872605404670851849151399521829361716616202347758861928540370307023995178835203728854602878241932693251391206403298092578236343785032806571) (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795874841763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-67357066710421155635558872605404670851849151399521829361716616202347758861928540370307023995178835203728854602878241932693251391206403298092578236343785032806571 : Int) * 795874841763 + (1 : Int) * 208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720) * (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 : Int) = (-67357066710159280263308023362263331811061583757342683095744305483642786169966227048936017662607970251514606315685201068671603862232733891248430819458934637097131 : Int) * 208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 * 795874841763 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2))))) + ((q11EdgeS000G001082E0LogUp - q11EdgeS000G001082E0LogDown) / q11EdgeS000G001082E0LogDown)) = N3.frac (-67357066710159280263308023362263331811061583757342683095744305483642786169966227048936017662607970251514606315685201068671603862232733891248430819458934637097131) (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G001082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-67357066710159280263308023362263331811061583757342683095744305483642786169966227048936017662607970251514606315685201068671603862232733891248430819458934637097131 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720) * (19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000 : Int) = (34908312028409490211587472586512773314334290003165669785218748757996291170999818532708718390013981273320257600708240090199588178813610234318009756900548412164483717620828044613 : Int) * 208420020451771362527481522130739600116987038929145104588788945496742256605576631150908096827557412043755177088021526928479096965559894615875503077178494125342720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2))))) + ((q11EdgeS000G001082E0LogUp - q11EdgeS000G001082E0LogDown) / q11EdgeS000G001082E0LogDown)) + ((q11EdgeS000G001082E0LogK : Rat) * L2.hi)) = N3.frac (34908312028409490211587472586512773314334290003165669785218748757996291170999818532708718390013981273320257600708240090199588178813610234318009756900548412164483717620828044613) (19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1931030595597 : Int) * 19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000 ≤ (34908312024650068000882491913503755437651339818001428855930769620608486537195715648079289738071225570708787134609775561781938488039283360661135824325528176710859325184654082747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11966269676172287617750669743975845832744695681249786968036483402174764707142273739668914532412009978497332717788904089759117577743341142078390017570402745527922296638167580672 rfl
  have hInt115 : (34908312024650068000882491913503755437651339818001428855930769620608486537195715648079289738071225570708787134609775561781938488039283360661135824325528176710859325184654082747 : Int) * 1099511627776 < ((1931030595597 : Int)+1) * 19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7910212376799682227780939040770286075384714006664594496806212358241481383324857984775293310181889943278025204576430128121045325618922977630196015027949126472077703361832419327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2))))) + ((q11EdgeS000G001082E0LogK : Rat) * L2.lo))) = N3.frac (1931030595597) 1099511627776 := root129_rdn_cert (1931030595597 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1931030595806 : Int)-1) * 19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000 < (34908312028409490211587472586512773314334290003165669785218748757996291170999818532708718390013981273320257600708240090199588178813610234318009756900548412164483717620828044613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11186437047484312037941276035534202497682630663927296299549178720620335676259102705706350622325292518095042400485607842108424403562955539875465556866554855924577293430777970687 rfl
  have hInt119 : (34908312028409490211587472586512773314334290003165669785218748757996291170999818532708718390013981273320257600708240090199588178813610234318009756900548412164483717620828044613 : Int) * 1099511627776 ≤ (1931030595806 : Int) * 19876482052971969845531608784746131908129409687914381464842695760416246090467131724444207842593899921775357922365334217880162903362264119708586032598351872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8690045005487657807590332749211929410446779023987085165293517039795910414208029018737857220268607403680315521879726375771738499799308579833120475731797016075422706569222029312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2))))) + ((q11EdgeS000G001082E0LogUp - q11EdgeS000G001082E0LogDown) / q11EdgeS000G001082E0LogDown)) + ((q11EdgeS000G001082E0LogK : Rat) * L2.hi))) = N3.frac (1931030595806) 1099511627776 := root129_rup_cert (1931030595806 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G001082E0LogPositive.lo = N3.frac (1931030595597) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G001082E0LogPositive.hi = N3.frac (965515297903) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1931030595597 : Int) * 1099511627776 = (1931030595597 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2))))) + ((q11EdgeS000G001082E0LogK : Rat) * L2.lo))) = q11EdgeS000G001082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1931030595806 : Int) * 549755813888 = (965515297903 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G001082E0LogY * q11EdgeS000G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G001082E0LogY) * q11EdgeS000G001082E0LogP6) / ((1 : Rat) - (q11EdgeS000G001082E0LogY ^ 2))))) + ((q11EdgeS000G001082E0LogUp - q11EdgeS000G001082E0LogDown) / q11EdgeS000G001082E0LogDown)) + ((q11EdgeS000G001082E0LogK : Rat) * L2.hi))) = q11EdgeS000G001082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G001082E0LogValue : QI := ⟨((1931030595597 : Rat) / 1099511627776), ((965515297903 : Rat) / 549755813888)⟩
theorem q11EdgeS000G001082E0LogValue_exact : logI q11EdgeS000G001082E0LogArgument = q11EdgeS000G001082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G001082E0LogArgument q11EdgeS000G001082E0LogK q11EdgeS000G001082E0LogPositive q11EdgeS000G001082E0LogValue q11EdgeS000G001082E0LogK_exact q11EdgeS000G001082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E0LogArgument = N3.frac (9048073350570294800469216247392666525048401) (1562504136309100557352723993072110025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562504136309100557352723993072110025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562504136309100557352723993072110024999999 rfl
  have hInt7 : (0 : Int) * 1562504136309100557352723993072110025000000 < (9048073350570294800469216247392666525048401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9048073350570294800469216247392666525048400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G001082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082E0LogPositive.lo = N3.frac (1931030595597) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G001082E0LogPositive.hi = N3.frac (965515297903) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G001082E0LogValue.lo = N3.frac (1931030595597) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G001082E0LogValue.hi = N3.frac (965515297903) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1931030595597 : Int) * 1099511627776 = (1931030595597 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G001082E0LogPositive.lo = q11EdgeS000G001082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (965515297903 : Int) * 549755813888 = (965515297903 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G001082E0LogPositive.hi = q11EdgeS000G001082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G001082E0AtanMagnitude : Rat := ((3007999751490713704201 : Rat) / 3293266175000000000)
def q11EdgeS000G001082E0AtanReduced : Rat := ((3293266175000000000 : Rat) / 3007999751490713704201)
def q11EdgeS000G001082E0AtanRatio : Rat := ((3293266175000000000 : Rat) / 3007999751490713704201)
def q11EdgeS000G001082E0AtanDown : Rat := ((150473103 : Rat) / 137438953472)
def q11EdgeS000G001082E0AtanUp : Rat := ((1203784825 : Rat) / 1099511627776)
def q11EdgeS000G001082E0AtanIndex : Nat := 0
theorem q11EdgeS000G001082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G001082E0AtanArgument = q11EdgeS000G001082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G001082E0AtanArgument = N3.frac (3007999751490713704201) (3293266175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (0 : Int) * 3293266175000000000 ≤ (3007999751490713704201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007999751490713704201 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G001082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G001082E0AtanMagnitude = N3.frac (3007999751490713704201) (3293266175000000000) := rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007999751490713704201 : Int) * 3293266175000000000 = (3007999751490713704201 : Int) * 3293266175000000000 := rfl
  have hBridge11 : q11EdgeS000G001082E0AtanArgument = q11EdgeS000G001082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G001082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G001082E0AtanMagnitude = q11EdgeS000G001082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G001082E0AtanMagnitude = N3.frac (3007999751490713704201) (3293266175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt5 : (1 : Int) * 3293266175000000000 < (3007999751490713704201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3004706485315713704200 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3293266175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3293266175000000000 * (3007999751490713704201 : Int) = (3293266175000000000 : Int) * 1 * (3007999751490713704201 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G001082E0AtanMagnitude) = N3.frac (3293266175000000000) (3007999751490713704201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G001082E0AtanReduced = N3.frac (3293266175000000000) (3007999751490713704201) := rfl
  have hInt14 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3293266175000000000 : Int) * 3007999751490713704201 = (3293266175000000000 : Int) * 3007999751490713704201 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G001082E0AtanMagnitude) = q11EdgeS000G001082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G001082E0AtanIndex_exact : atIdx q11EdgeS000G001082E0AtanReduced = q11EdgeS000G001082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G001082E0AtanReduced = N3.frac (3293266175000000000) (3007999751490713704201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007999751490713704201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007999751490713704200 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3293266175000000000 : Int) * 8 < (1 : Int) * 3007999751490713704201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2981653622090713704200 rfl
  have hBridge13 : q11EdgeS000G001082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G001082E0AtanIndex]
theorem q11EdgeS000G001082E0AtanRatio_exact : (q11EdgeS000G001082E0AtanReduced - (q11EdgeS000G001082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G001082E0AtanReduced * ((q11EdgeS000G001082E0AtanIndex : Rat) / 4)) = q11EdgeS000G001082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G001082E0AtanReduced = N3.frac (3293266175000000000) (3007999751490713704201) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G001082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G001082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G001082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G001082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3293266175000000000 : Int) * 1 - (0 : Int) * 3007999751490713704201) * (3007999751490713704201 : Int) = (3293266175000000000 : Int) * 3007999751490713704201 * 1 := rfl
  have hBridge16 : (q11EdgeS000G001082E0AtanReduced - ((q11EdgeS000G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3293266175000000000) (3007999751490713704201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3293266175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007999751490713704201 * 1 := rfl
  have hBridge22 : (q11EdgeS000G001082E0AtanReduced * ((q11EdgeS000G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G001082E0AtanReduced * ((q11EdgeS000G001082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3293266175000000000 : Int) * 1 * (3007999751490713704201 : Int) = (3293266175000000000 : Int) * 3007999751490713704201 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082E0AtanReduced - ((q11EdgeS000G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082E0AtanReduced * ((q11EdgeS000G001082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3293266175000000000) (3007999751490713704201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G001082E0AtanRatio = N3.frac (3293266175000000000) (3007999751490713704201) := rfl
  have hInt35 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007999751490713704201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3293266175000000000 : Int) * 3007999751490713704201 = (3293266175000000000 : Int) * 3007999751490713704201 := rfl
  have hBridge38 : ((q11EdgeS000G001082E0AtanReduced - ((q11EdgeS000G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G001082E0AtanReduced * ((q11EdgeS000G001082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G001082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G001082E0AtanDown_exact : rdn q11EdgeS000G001082E0AtanRatio = q11EdgeS000G001082E0AtanDown := by
  have hBridge1 : q11EdgeS000G001082E0AtanRatio = N3.frac (3293266175000000000) (3007999751490713704201) := rfl
  have hInt2 : 0 < (3007999751490713704201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (1203784824 : Int) * 3007999751490713704201 ≤ (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1333598742754011154376 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 < ((1203784824 : Int)+1) * 3007999751490713704201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1674401008736702549824 rfl
  have hBridge5 : (rdn q11EdgeS000G001082E0AtanRatio) = N3.frac (1203784824) 1099511627776 := root129_rdn_cert (1203784824 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1203784824 : Int) * 137438953472 = (150473103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G001082E0AtanRatio) = q11EdgeS000G001082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G001082E0AtanUp_exact : rup q11EdgeS000G001082E0AtanRatio = q11EdgeS000G001082E0AtanUp := by
  have hBridge1 : q11EdgeS000G001082E0AtanRatio = N3.frac (3293266175000000000) (3007999751490713704201) := rfl
  have hInt2 : 0 < (3007999751490713704201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((1203784825 : Int)-1) * 3007999751490713704201 < (3293266175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1333598742754011154375 rfl
  have hInt4 : (3293266175000000000 : Int) * 1099511627776 ≤ (1203784825 : Int) * 3007999751490713704201 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1674401008736702549825 rfl
  have hBridge5 : (rup q11EdgeS000G001082E0AtanRatio) = N3.frac (1203784825) 1099511627776 := root129_rup_cert (1203784825 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G001082E0AtanUp = N3.frac (1203784825) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1203784825 : Int) * 1099511627776 = (1203784825 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G001082E0AtanRatio) = q11EdgeS000G001082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G001082E0AtanH0 : Rat := ((84171732535368962481718450945822782946067460259994564201902569676416051839431828569349165008995869025243041826903 : Rat) / (35 * 2 ^ 370))
def q11EdgeS000G001082E0AtanH1 : Rat := ((4456012993470191961797551927150239059557590679173581980725685176119870064037791816992524379 : Rat) / (105 * 2 ^ 296))
def q11EdgeS000G001082E0AtanH2 : Rat := ((47179866272597415620042496739245887193349467720380258329587723783703 : Rat) / (35 * 2 ^ 222))
def q11EdgeS000G001082E0AtanH3 : Rat := ((356811590522652630384636610111683840720090165 : Rat) / (7 * 2 ^ 148))
def q11EdgeS000G001082E0AtanH4 : Rat := ((18889447406079259215013 : Rat) / (9 * 2 ^ 74))
def q11EdgeS000G001082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G001082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G001082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G001082E0AtanP1 : Rat := ((22642154726448609 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G001082E0AtanP2 : Rat := ((512667170656439083855153518034881 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G001082E0AtanP3 : Rat := ((11607889401173727831603089008798183631569715930529 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G001082E0AtanP4 : Rat := ((262827627868878435225740758825566079250910030715679543723932684161 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G001082E0AtanP5 : Rat := ((5950983816592602009776620685241301547012261465016500241199696348412301212394782049 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G001082E0AtanP6 : Rat := ((134743096349881365711278600847649574302060202155774658207819431741672883071924938183096524354219841 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G001082E0AtanH6_exact : hsum (-q11EdgeS000G001082E0AtanDown ^ 2) 6 0 = q11EdgeS000G001082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge8 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (-22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G001082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G001082E0AtanH5_exact : hsum (-q11EdgeS000G001082E0AtanDown ^ 2) 5 1 = q11EdgeS000G001082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge8 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (-22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22642154726448609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH6)) = q11EdgeS000G001082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E0AtanDown ^ 2) 5 0 q11EdgeS000G001082E0AtanH6 q11EdgeS000G001082E0AtanH5 q11EdgeS000G001082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dccba114b4470bfe : q11EdgeS000G001082E0AtanH4 = N3.frac (18889447406079259215013) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanH4_exact : hsum (-q11EdgeS000G001082E0AtanDown ^ 2) 4 2 = q11EdgeS000G001082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge8 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (-22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E0AtanH4 = N3.frac (18889447406079259215013) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dccba114b4470bfe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-22642154726448609 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-2058377702404419 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH5) = N3.frac (-2058377702404419) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-2058377702404419 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18889447406079259215013 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH5)) = N3.frac (18889447406079259215013) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18889447406079259215013 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18889447406079259215013 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH5)) = q11EdgeS000G001082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E0AtanDown ^ 2) 4 1 q11EdgeS000G001082E0AtanH5 q11EdgeS000G001082E0AtanH4 q11EdgeS000G001082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_693158689fbc3634 : q11EdgeS000G001082E0AtanH3 = N3.frac (356811590522652630384636610111683840720090165) (((7 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanH3_exact : hsum (-q11EdgeS000G001082E0AtanDown ^ 2) 3 3 = q11EdgeS000G001082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge8 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (-22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E0AtanH3 = N3.frac (356811590522652630384636610111683840720090165) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_693158689fbc3634
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E0AtanH4 = N3.frac (18889447406079259215013) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_dccba114b4470bfe
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-22642154726448609 : Int) * (18889447406079259215013 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (-47521976762839990697464384277625085213 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH4) = N3.frac (-47521976762839990697464384277625085213) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 148 : Nat) : Int) + (-47521976762839990697464384277625085213 : Int) * 7) * (((7 * 2 ^ 148 : Nat) : Int) : Int) = (356811590522652630384636610111683840720090165 : Int) * 7 * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH4)) = N3.frac (356811590522652630384636610111683840720090165) (((7 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (356811590522652630384636610111683840720090165 : Int) * ((7 * 2 ^ 148 : Nat) : Int) = (356811590522652630384636610111683840720090165 : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH4)) = q11EdgeS000G001082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E0AtanDown ^ 2) 3 2 q11EdgeS000G001082E0AtanH4 q11EdgeS000G001082E0AtanH3 q11EdgeS000G001082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7a2ece19fd338bf1 : q11EdgeS000G001082E0AtanH2 = N3.frac (47179866272597415620042496739245887193349467720380258329587723783703) (((35 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanH2_exact : hsum (-q11EdgeS000G001082E0AtanDown ^ 2) 2 4 = q11EdgeS000G001082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge8 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (-22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E0AtanH2 = N3.frac (47179866272597415620042496739245887193349467720380258329587723783703) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7a2ece19fd338bf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E0AtanH3 = N3.frac (356811590522652630384636610111683840720090165) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_693158689fbc3634
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-22642154726448609 : Int) * (356811590522652630384636610111683840720090165 : Int) * (((7 * 2 ^ 222 : Nat) : Int) : Int) = (-8078983240804124955932607693297103107003813148702468718830485 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH3) = N3.frac (-8078983240804124955932607693297103107003813148702468718830485) (((7 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 222 : Nat) : Int) + (-8078983240804124955932607693297103107003813148702468718830485 : Int) * 5) * (((35 * 2 ^ 222 : Nat) : Int) : Int) = (47179866272597415620042496739245887193349467720380258329587723783703 : Int) * 5 * ((7 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH3)) = N3.frac (47179866272597415620042496739245887193349467720380258329587723783703) (((35 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (47179866272597415620042496739245887193349467720380258329587723783703 : Int) * ((35 * 2 ^ 222 : Nat) : Int) = (47179866272597415620042496739245887193349467720380258329587723783703 : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH3)) = q11EdgeS000G001082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E0AtanDown ^ 2) 2 3 q11EdgeS000G001082E0AtanH3 q11EdgeS000G001082E0AtanH2 q11EdgeS000G001082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8b09ec9674c2a15a : q11EdgeS000G001082E0AtanH1 = N3.frac (4456012993470191961797551927150239059557590679173581980725685176119870064037791816992524379) (((105 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanH1_exact : hsum (-q11EdgeS000G001082E0AtanDown ^ 2) 1 5 = q11EdgeS000G001082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge8 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (-22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E0AtanH1 = N3.frac (4456012993470191961797551927150239059557590679173581980725685176119870064037791816992524379) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8b09ec9674c2a15a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E0AtanH2 = N3.frac (47179866272597415620042496739245887193349467720380258329587723783703) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_7a2ece19fd338bf1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-22642154726448609 : Int) * (47179866272597415620042496739245887193349467720380258329587723783703 : Int) * (((35 * 2 ^ 296 : Nat) : Int) : Int) = (-1068253832117304891005415091889247498810656884522513624018947613009731502409261219127 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH2) = N3.frac (-1068253832117304891005415091889247498810656884522513624018947613009731502409261219127) (((35 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 296 : Nat) : Int) + (-1068253832117304891005415091889247498810656884522513624018947613009731502409261219127 : Int) * 3) * (((105 * 2 ^ 296 : Nat) : Int) : Int) = (4456012993470191961797551927150239059557590679173581980725685176119870064037791816992524379 : Int) * 3 * ((35 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH2)) = N3.frac (4456012993470191961797551927150239059557590679173581980725685176119870064037791816992524379) (((105 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (4456012993470191961797551927150239059557590679173581980725685176119870064037791816992524379 : Int) * ((105 * 2 ^ 296 : Nat) : Int) = (4456012993470191961797551927150239059557590679173581980725685176119870064037791816992524379 : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH2)) = q11EdgeS000G001082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E0AtanDown ^ 2) 1 4 q11EdgeS000G001082E0AtanH2 q11EdgeS000G001082E0AtanH1 q11EdgeS000G001082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9b4cd03b7cb39afb : q11EdgeS000G001082E0AtanH0 = N3.frac (84171732535368962481718450945822782946067460259994564201902569676416051839431828569349165008995869025243041826903) (((35 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanH0_exact : hsum (-q11EdgeS000G001082E0AtanDown ^ 2) 0 6 = q11EdgeS000G001082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge8 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (-22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G001082E0AtanH0 = N3.frac (84171732535368962481718450945822782946067460259994564201902569676416051839431828569349165008995869025243041826903) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9b4cd03b7cb39afb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G001082E0AtanH1 = N3.frac (4456012993470191961797551927150239059557590679173581980725685176119870064037791816992524379) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8b09ec9674c2a15a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-22642154726448609 : Int) * (4456012993470191961797551927150239059557590679173581980725685176119870064037791816992524379 : Int) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (-33631245220405840533643107056115077002292879619964246738743298319620675738044389807093114241291421507712937 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH1) = N3.frac (-33631245220405840533643107056115077002292879619964246738743298319620675738044389807093114241291421507712937) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 370 : Nat) : Int) + (-33631245220405840533643107056115077002292879619964246738743298319620675738044389807093114241291421507712937 : Int) * 1) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (84171732535368962481718450945822782946067460259994564201902569676416051839431828569349165008995869025243041826903 : Int) * 1 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH1)) = N3.frac (84171732535368962481718450945822782946067460259994564201902569676416051839431828569349165008995869025243041826903) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (84171732535368962481718450945822782946067460259994564201902569676416051839431828569349165008995869025243041826903 : Int) * ((35 * 2 ^ 370 : Nat) : Int) = (84171732535368962481718450945822782946067460259994564201902569676416051839431828569349165008995869025243041826903 : Int) * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G001082E0AtanDown ^ 2)) * q11EdgeS000G001082E0AtanH1)) = q11EdgeS000G001082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G001082E0AtanDown ^ 2) 0 5 q11EdgeS000G001082E0AtanH1 q11EdgeS000G001082E0AtanH0 q11EdgeS000G001082E0AtanH1_exact hBridge33
theorem q11EdgeS000G001082E0AtanP0_exact : (q11EdgeS000G001082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G001082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G001082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G001082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fb501ecab2c74e10 : q11EdgeS000G001082E0AtanP1 = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanP1_exact : (q11EdgeS000G001082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G001082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G001082E0AtanP1 = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fb501ecab2c74e10
  have hBridge2 : q11EdgeS000G001082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge10 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22642154726448609 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E0AtanP0 * (q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22642154726448609 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (22642154726448609 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E0AtanP0 * (q11EdgeS000G001082E0AtanDown ^ 2)) = q11EdgeS000G001082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0AtanDown ^ 2) 0 q11EdgeS000G001082E0AtanP0 q11EdgeS000G001082E0AtanP1 q11EdgeS000G001082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e4ee97d85fda5df7 : q11EdgeS000G001082E0AtanP2 = N3.frac (512667170656439083855153518034881) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanP2_exact : (q11EdgeS000G001082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G001082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G001082E0AtanP2 = N3.frac (512667170656439083855153518034881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e4ee97d85fda5df7
  have hBridge2 : q11EdgeS000G001082E0AtanP1 = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_fb501ecab2c74e10
  have hBridge3 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge10 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22642154726448609 : Int) * (22642154726448609 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (512667170656439083855153518034881 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E0AtanP1 * (q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (512667170656439083855153518034881) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (512667170656439083855153518034881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (512667170656439083855153518034881 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E0AtanP1 * (q11EdgeS000G001082E0AtanDown ^ 2)) = q11EdgeS000G001082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0AtanDown ^ 2) 1 q11EdgeS000G001082E0AtanP1 q11EdgeS000G001082E0AtanP2 q11EdgeS000G001082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_24bd41115eb737ce : q11EdgeS000G001082E0AtanP3 = N3.frac (11607889401173727831603089008798183631569715930529) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanP3_exact : (q11EdgeS000G001082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G001082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G001082E0AtanP3 = N3.frac (11607889401173727831603089008798183631569715930529) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_24bd41115eb737ce
  have hBridge2 : q11EdgeS000G001082E0AtanP2 = N3.frac (512667170656439083855153518034881) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e4ee97d85fda5df7
  have hBridge3 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge10 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (512667170656439083855153518034881 : Int) * (22642154726448609 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (11607889401173727831603089008798183631569715930529 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E0AtanP2 * (q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (11607889401173727831603089008798183631569715930529) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11607889401173727831603089008798183631569715930529 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (11607889401173727831603089008798183631569715930529 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E0AtanP2 * (q11EdgeS000G001082E0AtanDown ^ 2)) = q11EdgeS000G001082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0AtanDown ^ 2) 2 q11EdgeS000G001082E0AtanP2 q11EdgeS000G001082E0AtanP3 q11EdgeS000G001082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2ee3f5ae80dfce57 : q11EdgeS000G001082E0AtanP4 = N3.frac (262827627868878435225740758825566079250910030715679543723932684161) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanP4_exact : (q11EdgeS000G001082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G001082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G001082E0AtanP4 = N3.frac (262827627868878435225740758825566079250910030715679543723932684161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2ee3f5ae80dfce57
  have hBridge2 : q11EdgeS000G001082E0AtanP3 = N3.frac (11607889401173727831603089008798183631569715930529) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_24bd41115eb737ce
  have hBridge3 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge10 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11607889401173727831603089008798183631569715930529 : Int) * (22642154726448609 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (262827627868878435225740758825566079250910030715679543723932684161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E0AtanP3 * (q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (262827627868878435225740758825566079250910030715679543723932684161) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262827627868878435225740758825566079250910030715679543723932684161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (262827627868878435225740758825566079250910030715679543723932684161 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E0AtanP3 * (q11EdgeS000G001082E0AtanDown ^ 2)) = q11EdgeS000G001082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0AtanDown ^ 2) 3 q11EdgeS000G001082E0AtanP3 q11EdgeS000G001082E0AtanP4 q11EdgeS000G001082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_510af32813234ebc : q11EdgeS000G001082E0AtanP5 = N3.frac (5950983816592602009776620685241301547012261465016500241199696348412301212394782049) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanP5_exact : (q11EdgeS000G001082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G001082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G001082E0AtanP5 = N3.frac (5950983816592602009776620685241301547012261465016500241199696348412301212394782049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_510af32813234ebc
  have hBridge2 : q11EdgeS000G001082E0AtanP4 = N3.frac (262827627868878435225740758825566079250910030715679543723932684161) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2ee3f5ae80dfce57
  have hBridge3 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge10 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262827627868878435225740758825566079250910030715679543723932684161 : Int) * (22642154726448609 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (5950983816592602009776620685241301547012261465016500241199696348412301212394782049 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E0AtanP4 * (q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (5950983816592602009776620685241301547012261465016500241199696348412301212394782049) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5950983816592602009776620685241301547012261465016500241199696348412301212394782049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (5950983816592602009776620685241301547012261465016500241199696348412301212394782049 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E0AtanP4 * (q11EdgeS000G001082E0AtanDown ^ 2)) = q11EdgeS000G001082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0AtanDown ^ 2) 4 q11EdgeS000G001082E0AtanP4 q11EdgeS000G001082E0AtanP5 q11EdgeS000G001082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eaea17c8858ab6b4 : q11EdgeS000G001082E0AtanP6 = N3.frac (134743096349881365711278600847649574302060202155774658207819431741672883071924938183096524354219841) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanP6_exact : (q11EdgeS000G001082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G001082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G001082E0AtanP6 = N3.frac (134743096349881365711278600847649574302060202155774658207819431741672883071924938183096524354219841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_eaea17c8858ab6b4
  have hBridge2 : q11EdgeS000G001082E0AtanP5 = N3.frac (5950983816592602009776620685241301547012261465016500241199696348412301212394782049) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_510af32813234ebc
  have hBridge3 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (150473103 : Int) * (150473103 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (22642154726448609 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G001082E0AtanDown ^ 2) = (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanDown) := pow_two q11EdgeS000G001082E0AtanDown
  have hBridge10 : (q11EdgeS000G001082E0AtanDown ^ 2) = N3.frac (22642154726448609) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5950983816592602009776620685241301547012261465016500241199696348412301212394782049 : Int) * (22642154726448609 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (134743096349881365711278600847649574302060202155774658207819431741672883071924938183096524354219841 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G001082E0AtanP5 * (q11EdgeS000G001082E0AtanDown ^ 2)) = N3.frac (134743096349881365711278600847649574302060202155774658207819431741672883071924938183096524354219841) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134743096349881365711278600847649574302060202155774658207819431741672883071924938183096524354219841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (134743096349881365711278600847649574302060202155774658207819431741672883071924938183096524354219841 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G001082E0AtanP5 * (q11EdgeS000G001082E0AtanDown ^ 2)) = q11EdgeS000G001082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G001082E0AtanDown ^ 2) 5 q11EdgeS000G001082E0AtanP5 q11EdgeS000G001082E0AtanP6 q11EdgeS000G001082E0AtanP5_exact hBridge19
def q11EdgeS000G001082E0AtanSeries : QI := ⟨((3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923 : Rat) / (455 * 2 ^ 481)), ((3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS000G001082E0AtanShifted : QI := ⟨((3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923 : Rat) / (455 * 2 ^ 481)), ((3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS000G001082E0AtanPositive : QI := ⟨((85052378711471650025820665053287872616092341469546467024834662596670495178190240029344985428547339015829522517638445462886349037042638796574317434913987750620711 : Rat) / (8678436279296875 * 2 ^ 481)), ((85052378711520929897608184432382708166926185145939227107272294108134148299145503108788804565080201754156207643223398231765362994500031080142920341319260457570777 : Rat) / (8678436279296875 * 2 ^ 481))⟩
def q11EdgeS000G001082E0AtanValue : QI := ⟨((862952520917 : Rat) / 549755813888), ((431476260459 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_81165d39726fc7a3 : q11EdgeS000G001082E0AtanSeries.lo = N3.frac (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e80f062bb2f46bcf : q11EdgeS000G001082E0AtanSeries.hi = N3.frac (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanSeries_exact : atser q11EdgeS000G001082E0AtanRatio = q11EdgeS000G001082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G001082E0AtanRatio q11EdgeS000G001082E0AtanDown q11EdgeS000G001082E0AtanUp q11EdgeS000G001082E0AtanH0 q11EdgeS000G001082E0AtanP6 q11EdgeS000G001082E0AtanSeries
    q11EdgeS000G001082E0AtanDown_exact q11EdgeS000G001082E0AtanUp_exact q11EdgeS000G001082E0AtanH0_exact q11EdgeS000G001082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E0AtanDown = N3.frac (150473103) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G001082E0AtanUp = N3.frac (1203784825) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G001082E0AtanH0 = N3.frac (84171732535368962481718450945822782946067460259994564201902569676416051839431828569349165008995869025243041826903) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9b4cd03b7cb39afb
  have hBridge7 : q11EdgeS000G001082E0AtanP6 = N3.frac (134743096349881365711278600847649574302060202155774658207819431741672883071924938183096524354219841) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_eaea17c8858ab6b4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (150473103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150473103 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G001082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (150473103 : Int) * (84171732535368962481718450945822782946067460259994564201902569676416051839431828569349165008995869025243041826903 : Int) * (((35 * 2 ^ 407 : Nat) : Int) : Int) = (12665581779483025034514756086171239037990252392650568838592998162884029239288165001794019549362631326409905832852883290009 : Int) * 137438953472 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanH0) = N3.frac (12665581779483025034514756086171239037990252392650568838592998162884029239288165001794019549362631326409905832852883290009) (((35 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (150473103 : Int) * (134743096349881365711278600847649574302060202155774658207819431741672883071924938183096524354219841 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (20275211815594622780453893167044261701860057911186702189295008757866213126788717631493716168094530619436623 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanP6) = N3.frac (20275211815594622780453893167044261701860057911186702189295008757866213126788717631493716168094530619436623) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20275211815594622780453893167044261701860057911186702189295008757866213126788717631493716168094530619436623 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (20275211815594622780453893167044261701860057911186702189295008757866213126788717631493716168094530619436623 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanP6) / (13 : Rat)) = N3.frac (20275211815594622780453893167044261701860057911186702189295008757866213126788717631493716168094530619436623) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((12665581779483025034514756086171239037990252392650568838592998162884029239288165001794019549362631326409905832852883290009 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (20275211815594622780453893167044261701860057911186702189295008757866213126788717631493716168094530619436623 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanH0) - ((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanP6) / (13 : Rat))) = N3.frac (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((12665581779483025034514756086171239037990252392650568838592998162884029239288165001794019549362631326409905832852883290009 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (20275211815594622780453893167044261701860057911186702189295008757866213126788717631493716168094530619436623 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (3110198981836705994776426939574854621146849821427416753466680994539383852271858285187173027338653862189481067028859679661826486352505037711971533 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanH0) + ((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanP6) / (13 : Rat))) = N3.frac (3110198981836705994776426939574854621146849821427416753466680994539383852271858285187173027338653862189481067028859679661826486352505037711971533) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1203784825 : Int) * 137438953472 - (150473103 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G001082E0AtanUp - q11EdgeS000G001082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((3110198981836705994776426939574854621146849821427416753466680994539383852271858285187173027338653862189481067028859679661826486352505037711971533 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 481 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693 : Int) * ((455 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanH0) + ((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G001082E0AtanUp - q11EdgeS000G001082E0AtanDown)) = N3.frac (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G001082E0AtanSeries.lo = N3.frac (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_81165d39726fc7a3
  have hBridge52 : q11EdgeS000G001082E0AtanSeries.hi = N3.frac (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e80f062bb2f46bcf
  have hInt53 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanH0) - ((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanP6) / (13 : Rat))) = q11EdgeS000G001082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanH0) + ((q11EdgeS000G001082E0AtanDown * q11EdgeS000G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G001082E0AtanUp - q11EdgeS000G001082E0AtanDown)) = q11EdgeS000G001082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6b8ad90900b877f2 : q11EdgeS000G001082E0AtanShifted.lo = N3.frac (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93c19035f3496c82 : q11EdgeS000G001082E0AtanShifted.hi = N3.frac (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanShifted_exact : atanS q11EdgeS000G001082E0AtanReduced = q11EdgeS000G001082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G001082E0AtanReduced q11EdgeS000G001082E0AtanRatio q11EdgeS000G001082E0AtanIndex q11EdgeS000G001082E0AtanSeries q11EdgeS000G001082E0AtanShifted
    q11EdgeS000G001082E0AtanIndex_exact q11EdgeS000G001082E0AtanRatio_exact q11EdgeS000G001082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E0AtanSeries.lo = N3.frac (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_81165d39726fc7a3
  have hBridge5 : q11EdgeS000G001082E0AtanSeries.hi = N3.frac (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e80f062bb2f46bcf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G001082E0AtanSeries.lo) = N3.frac (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G001082E0AtanSeries.hi) = N3.frac (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G001082E0AtanShifted.lo = N3.frac (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6b8ad90900b877f2
  have hBridge17 : q11EdgeS000G001082E0AtanShifted.hi = N3.frac (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_93c19035f3496c82
  have hInt18 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G001082E0AtanSeries.lo) = q11EdgeS000G001082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G001082E0AtanSeries.hi) = q11EdgeS000G001082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G001082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4cbe4a467ab37518 : q11EdgeS000G001082E0AtanPositive.lo = N3.frac (85052378711471650025820665053287872616092341469546467024834662596670495178190240029344985428547339015829522517638445462886349037042638796574317434913987750620711) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d2b89b3cd8d2c28 : q11EdgeS000G001082E0AtanPositive.hi = N3.frac (85052378711520929897608184432382708166926185145939227107272294108134148299145503108788804565080201754156207643223398231765362994500031080142920341319260457570777) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G001082E0AtanPositive_exact : atanP q11EdgeS000G001082E0AtanMagnitude = q11EdgeS000G001082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G001082E0AtanMagnitude q11EdgeS000G001082E0AtanReduced q11EdgeS000G001082E0AtanShifted q11EdgeS000G001082E0AtanPositive
    q11EdgeS000G001082E0AtanReduced_exact q11EdgeS000G001082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E0AtanMagnitude = N3.frac (3007999751490713704201) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (1 : Int) * 3293266175000000000 < (3007999751490713704201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3004706485315713704200 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G001082E0AtanShifted.lo = N3.frac (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6b8ad90900b877f2
  have hBridge24 : q11EdgeS000G001082E0AtanShifted.hi = N3.frac (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_93c19035f3496c82
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (3110198984420390522545967058324404094498740939637626277784881911946243544671787004652767207912223612773562491483132705684100790725616316938687693 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (85052378711471650025820665053287872616092341469546467024834662596670495178190240029344985428547339015829522517638445462886349037042638796574317434913987750620711 : Int) * 100000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082E0AtanShifted.hi) = N3.frac (85052378711471650025820665053287872616092341469546467024834662596670495178190240029344985428547339015829522517638445462886349037042638796574317434913987750620711) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (3110198981836705994776426939574854619727584994335793158834908472846285533141654231404103874088003249138846148153649445457266354585887894351407923 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (85052378711520929897608184432382708166926185145939227107272294108134148299145503108788804565080201754156207643223398231765362994500031080142920341319260457570777 : Int) * 200000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082E0AtanShifted.lo) = N3.frac (85052378711520929897608184432382708166926185145939227107272294108134148299145503108788804565080201754156207643223398231765362994500031080142920341319260457570777) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G001082E0AtanPositive.lo = N3.frac (85052378711471650025820665053287872616092341469546467024834662596670495178190240029344985428547339015829522517638445462886349037042638796574317434913987750620711) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4cbe4a467ab37518
  have hBridge46 : q11EdgeS000G001082E0AtanPositive.hi = N3.frac (85052378711520929897608184432382708166926185145939227107272294108134148299145503108788804565080201754156207643223398231765362994500031080142920341319260457570777) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4d2b89b3cd8d2c28
  have hInt47 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (85052378711471650025820665053287872616092341469546467024834662596670495178190240029344985428547339015829522517638445462886349037042638796574317434913987750620711 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (85052378711471650025820665053287872616092341469546467024834662596670495178190240029344985428547339015829522517638445462886349037042638796574317434913987750620711 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G001082E0AtanShifted.hi) = q11EdgeS000G001082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (85052378711520929897608184432382708166926185145939227107272294108134148299145503108788804565080201754156207643223398231765362994500031080142920341319260457570777 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (85052378711520929897608184432382708166926185145939227107272294108134148299145503108788804565080201754156207643223398231765362994500031080142920341319260457570777 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G001082E0AtanShifted.lo) = q11EdgeS000G001082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G001082E0AtanValue_exact : atanI q11EdgeS000G001082E0AtanArgument = q11EdgeS000G001082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G001082E0AtanArgument q11EdgeS000G001082E0AtanMagnitude q11EdgeS000G001082E0AtanPositive q11EdgeS000G001082E0AtanValue
    q11EdgeS000G001082E0AtanMagnitude_exact q11EdgeS000G001082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E0AtanArgument = N3.frac (3007999751490713704201) (3293266175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3293266175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3293266174999999999 rfl
  have hInt7 : (0 : Int) * 3293266175000000000 ≤ (3007999751490713704201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007999751490713704201 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G001082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G001082E0AtanPositive.lo = N3.frac (85052378711471650025820665053287872616092341469546467024834662596670495178190240029344985428547339015829522517638445462886349037042638796574317434913987750620711) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4cbe4a467ab37518
  have hBridge10 : q11EdgeS000G001082E0AtanPositive.hi = N3.frac (85052378711520929897608184432382708166926185145939227107272294108134148299145503108788804565080201754156207643223398231765362994500031080142920341319260457570777) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_4d2b89b3cd8d2c28
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1725905041834 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) ≤ (85052378711471650025820665053287872616092341469546467024834662596670495178190240029344985428547339015829522517638445462886349037042638796574317434913987750620711 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43162985034971293874041016538417209839410545519717560106367512381564274166276220039971072605599250791403106172727614500310438748445453668706806236302705988468736 rfl
  have hInt13 : (85052378711471650025820665053287872616092341469546467024834662596670495178190240029344985428547339015829522517638445462886349037042638796574317434913987750620711 : Int) * 1099511627776 < ((1725905041834 : Int)+1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11020806712838172117117535232971441783957227723712076797048793794794678972570877629811156890169824483168169677959031519336351906083208815056393763697294011531263 rfl
  have hBridge14 : (rdn q11EdgeS000G001082E0AtanPositive.lo) = N3.frac (1725905041834) 1099511627776 := root129_rdn_cert (1725905041834 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1725905041836 : Int)-1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) < (85052378711520929897608184432382708166926185145939227107272294108134148299145503108788804565080201754156207643223398231765362994500031080142920341319260457570777 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43162985332849839192589926739381612957370594418724096370423653486149245581017105921575541444580480406950233404283919650464651964613150972769577004155601999101951 rfl
  have hInt17 : (85052378711520929897608184432382708166926185145939227107272294108134148299145503108788804565080201754156207643223398231765362994500031080142920341319260457570777 : Int) * 1099511627776 ≤ (1725905041836 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11020806414959626798568625032007038665997178824705540532992652690209707557829991748206688051188594867621042446402726369182138689915511510993622995844398000898048 rfl
  have hBridge18 : (rup q11EdgeS000G001082E0AtanPositive.hi) = N3.frac (1725905041836) 1099511627776 := root129_rup_cert (1725905041836 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G001082E0AtanValue.lo = N3.frac (862952520917) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G001082E0AtanValue.hi = N3.frac (431476260459) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1725905041834 : Int) * 549755813888 = (862952520917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G001082E0AtanPositive.lo) = q11EdgeS000G001082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1725905041836 : Int) * 274877906944 = (431476260459 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G001082E0AtanPositive.hi) = q11EdgeS000G001082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G001082E0 : EV := ⟨⟨((-317901229283 : Rat) / 1099511627776), ((-158950614515 : Rat) / 549755813888)⟩, ⟨((1931030595597 : Rat) / 2199023255552), ((965515297903 : Rat) / 1099511627776)⟩, ⟨((862952520917 : Rat) / 549755813888), ((431476260459 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G001082E0AtU_exact : edge q11EdgeS000G001082E0U q11EdgeS000G001082Y = q11EdgeS000G001082E0 := by
  refine q11Edge082_exact q11EdgeS000G001082E0U q11EdgeS000G001082Y q11EdgeS000G001082E0LogArgument q11EdgeS000G001082E0AtanArgument q11EdgeS000G001082E0LogValue q11EdgeS000G001082E0AtanValue q11EdgeS000G001082E0
    q11EdgeS000G001082E0LogArgument_exact q11EdgeS000G001082E0AtanArgument_exact q11EdgeS000G001082E0LogValue_exact q11EdgeS000G001082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G001082E0U = N3.frac (3007999751490713704201) (1250001654522545245000) := rfl
  have hBridge5 : q11EdgeS000G001082Y = N3.frac (658653235000000) (250000330904509049) := rfl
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
  have hInt17 : 0 < (1250001654522545245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250001654522545244999 rfl
  have hInt18 : (0 : Int) * 1250001654522545245000 ≤ (3007999751490713704201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007999751490713704201 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G001082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250000330904509049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250000330904509048 rfl
  have hInt22 : (0 : Int) * 250000330904509049 ≤ (658653235000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658653235000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G001082E0LogValue.lo = N3.frac (1931030595597) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G001082E0LogValue.hi = N3.frac (965515297903) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1931030595597 : Int) * (2199023255552 : Int) = (1931030595597 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.lo) = N3.frac (1931030595597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (965515297903 : Int) * (1099511627776 : Int) = (965515297903 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.hi) = N3.frac (965515297903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G001082E0AtanValue.lo = N3.frac (862952520917) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G001082E0AtanValue.hi = N3.frac (431476260459) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1931030595597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-267992659955 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.lo) - (1 : Rat)) = N3.frac (-267992659955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (32338620091453574456954322944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007999751490713704201 : Int) * (-267992659955 : Int) * (32338620091453574456954322944000 : Int) = (-9483786524070298142002318211423 : Int) * 1250001654522545245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.lo) - (1 : Rat))) = N3.frac (-9483786524070298142002318211423) (32338620091453574456954322944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147486490448088928782123008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (658653235000000 : Int) * (862952520917 : Int) * (2147486490448088928782123008 : Int) = (8881038586771675257734375 : Int) * 250000330904509049 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G001082Y * q11EdgeS000G001082E0AtanValue.lo) = N3.frac (8881038586771675257734375) (2147486490448088928782123008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (32338620091453574456954322944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147486490448088928782123008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (549756541554710765768223490048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9483786524070298142002318211423 : Int) * 2147486490448088928782123008 + (8881038586771675257734375 : Int) * 32338620091453574456954322944000) * (549756541554710765768223490048000 : Int) = (-158950825030981519548059409594191 : Int) * 32338620091453574456954322944000 * 2147486490448088928782123008 := rfl
  have hBridge57 : ((q11EdgeS000G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E0AtanValue.lo)) = N3.frac (-158950825030981519548059409594191) (549756541554710765768223490048000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((965515297903 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-133996329873 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.hi) - (1 : Rat)) = N3.frac (-133996329873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250001654522545245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007999751490713704201 : Int) * (-133996329873 : Int) * (1374391353886776914420558725120000 : Int) = (-403060926958651697004318941896473 : Int) * 1250001654522545245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.hi) - (1 : Rat))) = N3.frac (-403060926958651697004318941896473) (1374391353886776914420558725120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250000330904509049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073743245224044464391061504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (658653235000000 : Int) * (431476260459 : Int) * (1073743245224044464391061504 : Int) = (4440519293390983357265625 : Int) * 250000330904509049 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G001082Y * q11EdgeS000G001082E0AtanValue.hi) = N3.frac (4440519293390983357265625) (1073743245224044464391061504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073743245224044464391061504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374391353886776914420558725120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-403060926958651697004318941896473 : Int) * 1073743245224044464391061504 + (4440519293390983357265625 : Int) * 1374391353886776914420558725120000) * (1374391353886776914420558725120000 : Int) = (-397377062263111238307018941896473 : Int) * 1374391353886776914420558725120000 * 1073743245224044464391061504 := rfl
  have hBridge77 : ((q11EdgeS000G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E0AtanValue.hi)) = N3.frac (-397377062263111238307018941896473) (1374391353886776914420558725120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (549756541554710765768223490048000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-317901229283 : Int) * 549756541554710765768223490048000 ≤ (-158950825030981519548059409594191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 460568247971758040473258671734784 rfl
  have hInt80 : (-158950825030981519548059409594191 : Int) * 1099511627776 < ((-317901229283 : Int)+1) * 549756541554710765768223490048000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89188293582952725294964818313215 rfl
  have hBridge81 : (rdn ((q11EdgeS000G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E0AtanValue.lo))) = N3.frac (-317901229283) 1099511627776 := root129_rdn_cert (-317901229283 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374391353886776914420558725120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-317901229030 : Int)-1) * 1374391353886776914420558725120000 < (-397377062263111238307018941896473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 428099884504082678702300255485951 rfl
  have hInt84 : (-397377062263111238307018941896473 : Int) * 1099511627776 ≤ (-317901229030 : Int) * 1374391353886776914420558725120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 946291469382694235718258469634048 rfl
  have hBridge85 : (rup ((q11EdgeS000G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E0AtanValue.hi))) = N3.frac (-317901229030) 1099511627776 := root129_rup_cert (-317901229030 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G001082E0.g.lo = N3.frac (-317901229283) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-317901229283 : Int) * 1099511627776 = (-317901229283 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E0AtanValue.lo))) = q11EdgeS000G001082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G001082E0.g.hi = N3.frac (-158950614515) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-317901229030 : Int) * 549755813888 = (-158950614515 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G001082Y * q11EdgeS000G001082E0AtanValue.hi))) = q11EdgeS000G001082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G001082E0.l.lo = N3.frac (1931030595597) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1931030595597 : Int) * 2199023255552 = (1931030595597 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.lo) = q11EdgeS000G001082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G001082E0.l.hi = N3.frac (965515297903) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (965515297903 : Int) * 1099511627776 = (965515297903 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G001082E0LogValue.hi) = q11EdgeS000G001082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G001082E0.a.lo = N3.frac (862952520917) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (862952520917 : Int) * 549755813888 = (862952520917 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G001082E0AtanValue.lo = q11EdgeS000G001082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G001082E0.a.hi = N3.frac (431476260459) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (431476260459 : Int) * 274877906944 = (431476260459 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G001082E0AtanValue.hi = q11EdgeS000G001082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G001082E0_exact : edge (q11EdgeS000G001082X) q11EdgeS000G001082Y = q11EdgeS000G001082E0 := by
  rw [q11EdgeS000G001082E0U_exact]
  exact q11EdgeS000G001082E0AtU_exact

end Li2Lean.P0.Q11Data
end
