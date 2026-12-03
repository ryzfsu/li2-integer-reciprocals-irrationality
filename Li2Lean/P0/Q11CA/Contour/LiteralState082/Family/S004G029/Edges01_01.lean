/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G029.Coordinates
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
def q11EdgeS004G029082P01U : Rat := ((297242732374326770023 : Rat) / 194642074687115822500)
def q11EdgeS004G029082P01LogArgument : Rat := ((119811348022278160950529038927851931420529 : Rat) / 37885537238504774011359883529851506250000)
def q11EdgeS004G029082P01AtanArgument : Rat := ((297242732374326770023 : Rat) / 177364331456250000000)
theorem q11EdgeS004G029082P01U_exact : q11EdgeS004G029082X - pinnedEdge 1 = q11EdgeS004G029082P01U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 32 - (12 : Int) * 389284149374231645000) * (194642074687115822500 : Int) = (297242732374326770023 : Int) * 389284149374231645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G029082X - pinnedEdge 1) = N3.frac (297242732374326770023) (194642074687115822500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082P01U = N3.frac (297242732374326770023) (194642074687115822500) := rfl
  have hInt9 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (297242732374326770023 : Int) * 194642074687115822500 = (297242732374326770023 : Int) * 194642074687115822500 := rfl
  have hBridge12 : (q11EdgeS004G029082X - pinnedEdge 1) = q11EdgeS004G029082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082P01LogArgument_exact : q11EdgeS004G029082P01U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082P01LogArgument := by
  have hBridge1 : q11EdgeS004G029082P01U = N3.frac (297242732374326770023) (194642074687115822500) := rfl
  have hInt2 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (297242732374326770023 : Int) * (297242732374326770023 : Int) * (37885537238504774011359883529851506250000 : Int) = (88353241949355647704864976427851931420529 : Int) * 194642074687115822500 * 194642074687115822500 := rfl
  have hBridge6 : (q11EdgeS004G029082P01U * q11EdgeS004G029082P01U) = N3.frac (88353241949355647704864976427851931420529) (37885537238504774011359883529851506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01U ^ 2) = (q11EdgeS004G029082P01U * q11EdgeS004G029082P01U) := pow_two q11EdgeS004G029082P01U
  have hBridge8 : (q11EdgeS004G029082P01U ^ 2) = N3.frac (88353241949355647704864976427851931420529) (37885537238504774011359883529851506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt10 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70945732582500000 : Int) * (70945732582500000 : Int) * (6061685958160763841817581364776241 : Int) = (5033296971667602119306250000000000 : Int) * 77856829874846329 * 77856829874846329 := rfl
  have hBridge14 : (q11EdgeS004G029082Y * q11EdgeS004G029082Y) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G029082Y ^ 2) = (q11EdgeS004G029082Y * q11EdgeS004G029082Y) := pow_two q11EdgeS004G029082Y
  have hBridge16 : (q11EdgeS004G029082Y ^ 2) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := hBridge15.trans hBridge14
  have hInt17 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((88353241949355647704864976427851931420529 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 37885537238504774011359883529851506250000) * (37885537238504774011359883529851506250000 : Int) = (119811348022278160950529038927851931420529 : Int) * 37885537238504774011359883529851506250000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082P01U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (119811348022278160950529038927851931420529) (37885537238504774011359883529851506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082P01LogArgument = N3.frac (119811348022278160950529038927851931420529) (37885537238504774011359883529851506250000) := rfl
  have hInt23 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119811348022278160950529038927851931420529 : Int) * 37885537238504774011359883529851506250000 = (119811348022278160950529038927851931420529 : Int) * 37885537238504774011359883529851506250000 := rfl
  have hBridge26 : ((q11EdgeS004G029082P01U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082P01AtanArgument_exact : q11EdgeS004G029082P01U / q11EdgeS004G029082Y = q11EdgeS004G029082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G029082P01U = N3.frac (297242732374326770023) (194642074687115822500) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (297242732374326770023 : Int) * 77856829874846329 * (177364331456250000000 : Int) = (297242732374326770023 : Int) * 194642074687115822500 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082P01U / q11EdgeS004G029082Y) = N3.frac (297242732374326770023) (177364331456250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082P01AtanArgument = N3.frac (297242732374326770023) (177364331456250000000) := rfl
  have hInt10 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (297242732374326770023 : Int) * 177364331456250000000 = (297242732374326770023 : Int) * 177364331456250000000 := rfl
  have hBridge13 : (q11EdgeS004G029082P01U / q11EdgeS004G029082Y) = q11EdgeS004G029082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082P01LogK : Int := 2
def q11EdgeS004G029082P01LogDown : Rat := ((217322327813 : Rat) / 274877906944)
def q11EdgeS004G029082P01LogUp : Rat := ((869289311253 : Rat) / 1099511627776)
def q11EdgeS004G029082P01LogY : Rat := ((-57555579131 : Rat) / 492200234757)
theorem q11EdgeS004G029082P01LogK_exact : logRed q11EdgeS004G029082P01LogArgument = q11EdgeS004G029082P01LogK := by
  have hBridge1 : q11EdgeS004G029082P01LogArgument = N3.frac (119811348022278160950529038927851931420529) (37885537238504774011359883529851506250000) := rfl
  have hInt2 : (37885537238504774011359883529851506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14869653067632750783634137463924714138431 : Int) * 119811348022278160950529038927851931420529 + (47024624923254645284946122073872844454189 : Int) * 37885537238504774011359883529851506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082P01LogArgument.num = (119811348022278160950529038927851931420529 : Int) ∧ q11EdgeS004G029082P01LogArgument.den = (37885537238504774011359883529851506250000 : Nat) := N3.canonical hInt2 (-14869653067632750783634137463924714138431) (47024624923254645284946122073872844454189) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 119811348022278160950529038927851931420529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (119811348022278160950529038927851931420529 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 119811348022278160950529038927851931420529 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 37885537238504774011359883529851506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37885537238504774011359883529851506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37885537238504774011359883529851506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119811348022278160950529038927851931420529 : Int) * 1 * (151542148954019096045439534119406025000000 : Int) = (119811348022278160950529038927851931420529 : Int) * 37885537238504774011359883529851506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082P01LogArgument / pow2z (2 : Int)) = N3.frac (119811348022278160950529038927851931420529) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (119811348022278160950529038927851931420529 : Int) * 3 ≤ (4 : Int) * 151542148954019096045439534119406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 246734551749241901330171019694068305738413 rfl
  have hBridge42 : (q11EdgeS004G029082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt45 : (2 : Int) * 151542148954019096045439534119406025000000 ≤ (119811348022278160950529038927851931420529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56349746158796290760708048544743744261587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G029082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 119811348022278160950529038927851931420529 : Int) - (Nat.log2 37885537238504774011359883529851506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G029082P01LogDown_exact : rdn (q11EdgeS004G029082P01LogArgument / pow2z q11EdgeS004G029082P01LogK) = q11EdgeS004G029082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G029082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P01LogArgument = N3.frac (119811348022278160950529038927851931420529) (37885537238504774011359883529851506250000) := rfl
  have hInt10 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119811348022278160950529038927851931420529 : Int) * 1 * (151542148954019096045439534119406025000000 : Int) = (119811348022278160950529038927851931420529 : Int) * 37885537238504774011359883529851506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P01LogArgument / pow2z q11EdgeS004G029082P01LogK) = N3.frac (119811348022278160950529038927851931420529) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151542148954019096045439534119406025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869289311252 : Int) * 151542148954019096045439534119406025000000 ≤ (119811348022278160950529038927851931420529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124646839976133489649129139702267473013504 rfl
  have hInt18 : (119811348022278160950529038927851931420529 : Int) * 1099511627776 < ((869289311252 : Int)+1) * 151542148954019096045439534119406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26895308977885606396310394417138551986495 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082P01LogArgument / pow2z q11EdgeS004G029082P01LogK)) = N3.frac (869289311252) 1099511627776 := root129_rdn_cert (869289311252 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P01LogDown = N3.frac (217322327813) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869289311252 : Int) * 274877906944 = (217322327813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082P01LogArgument / pow2z q11EdgeS004G029082P01LogK)) = q11EdgeS004G029082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P01LogUp_exact : rup (q11EdgeS004G029082P01LogArgument / pow2z q11EdgeS004G029082P01LogK) = q11EdgeS004G029082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G029082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P01LogArgument = N3.frac (119811348022278160950529038927851931420529) (37885537238504774011359883529851506250000) := rfl
  have hInt10 : (37885537238504774011359883529851506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119811348022278160950529038927851931420529 : Int) * 1 * (151542148954019096045439534119406025000000 : Int) = (119811348022278160950529038927851931420529 : Int) * 37885537238504774011359883529851506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P01LogArgument / pow2z q11EdgeS004G029082P01LogK) = N3.frac (119811348022278160950529038927851931420529) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151542148954019096045439534119406025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869289311253 : Int)-1) * 151542148954019096045439534119406025000000 < (119811348022278160950529038927851931420529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124646839976133489649129139702267473013503 rfl
  have hInt18 : (119811348022278160950529038927851931420529 : Int) * 1099511627776 ≤ (869289311253 : Int) * 151542148954019096045439534119406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26895308977885606396310394417138551986496 rfl
  have hBridge19 : (rup (q11EdgeS004G029082P01LogArgument / pow2z q11EdgeS004G029082P01LogK)) = N3.frac (869289311253) 1099511627776 := root129_rup_cert (869289311253 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P01LogUp = N3.frac (869289311253) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869289311253 : Int) * 1099511627776 = (869289311253 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082P01LogArgument / pow2z q11EdgeS004G029082P01LogK)) = q11EdgeS004G029082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P01LogY_exact : logCoordinate q11EdgeS004G029082P01LogDown = q11EdgeS004G029082P01LogY := by
  have hBridge1 : q11EdgeS004G029082P01LogDown = N3.frac (217322327813) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((217322327813 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-57555579131 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082P01LogDown - (1 : Rat)) = N3.frac (-57555579131) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((217322327813 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (492200234757 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082P01LogDown + (1 : Rat)) = N3.frac (492200234757) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57555579131 : Int) * 274877906944 * (492200234757 : Int) = (-57555579131 : Int) * 274877906944 * (492200234757 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082P01LogDown - (1 : Rat)) / (q11EdgeS004G029082P01LogDown + (1 : Rat))) = N3.frac (-57555579131) (492200234757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082P01LogDown = ((q11EdgeS004G029082P01LogDown - (1 : Rat)) / (q11EdgeS004G029082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082P01LogDown = N3.frac (-57555579131) (492200234757) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt23 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57555579131 : Int) * 492200234757 = (-57555579131 : Int) * 492200234757 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082P01LogDown = q11EdgeS004G029082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082P01LogH0 : Rat := ((46107563962961836551102224145244050664134855413411840062086536805208368049614261977165064577734923653949244942787003124 : Rat) / 45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695)
def q11EdgeS004G029082P01LogH1 : Rat := ((63673600363437810547764583959290073606570690185242363166302941743559763591373696778188458784189 : Rat) / 189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055)
def q11EdgeS004G029082P01LogH2 : Rat := ((157946479537941218422857658353755473371903541412543816768425673241167264 : Rat) / 782012308186032405779701985093166985352027038965315617788540942585555695)
def q11EdgeS004G029082P01LogH3 : Rat := ((93219650499371072423746653473811853741849900225 : Rat) / 645594692248241833828698076425181258800706248411)
def q11EdgeS004G029082P01LogH4 : Rat := ((299409509360583138197332 : Rat) / 2664871782043305019339539)
def q11EdgeS004G029082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P01LogP1 : Rat := ((3312644689104802715161 : Rat) / 242261071094845910849049)
def q11EdgeS004G029082P01LogP2 : Rat := ((10973614836254255036552716468963117699255921 : Rat) / 58690426568021984893518006947743750800064204401)
def q11EdgeS004G029082P01LogP3 : Rat := ((36351686907599327230458335426203589170779561273703204950205718281 : Rat) / 14218405603382407377812763365330308824582309799369374868882562592464649)
def q11EdgeS004G029082P01LogP4 : Rat := ((120420222574459500578549869103442827030471437934544071785065945469034074690357053558241 : Rat) / 3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801)
def q11EdgeS004G029082P01LogP5 : Rat := ((398909410772101537923220952359829149215718803085783638612633566290450744579632949658972290389500553047191801 : Rat) / 834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249)
def q11EdgeS004G029082P01LogP6 : Rat := ((1321445141028128338322280880172647413054673733463437926116907142201185087311822349035678555661984273452025290153051701911137594961 : Rat) / 202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201)
theorem q11EdgeS004G029082P01LogH6_exact : hsum (q11EdgeS004G029082P01LogY ^ 2) 6 0 = q11EdgeS004G029082P01LogH6 := by
  have hBridge1 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt2 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge6 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge8 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082P01LogH5_exact : hsum (q11EdgeS004G029082P01LogY ^ 2) 5 1 = q11EdgeS004G029082P01LogH5 := by
  have hBridge1 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt2 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge6 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge8 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3312644689104802715161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 242261071094845910849049 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH6)) = q11EdgeS004G029082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 5 0 q11EdgeS004G029082P01LogH6 q11EdgeS004G029082P01LogH5 q11EdgeS004G029082P01LogH6_exact hBridge32
theorem q11EdgeS004G029082P01LogH4_exact : hsum (q11EdgeS004G029082P01LogY ^ 2) 4 2 = q11EdgeS004G029082P01LogH4 := by
  have hBridge1 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt2 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge6 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge8 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P01LogH4 = N3.frac (299409509360583138197332) (2664871782043305019339539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2664871782043305019339539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3312644689104802715161 : Int) * (1 : Int) * (2664871782043305019339539 : Int) = (3312644689104802715161 : Int) * 242261071094845910849049 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH5) = N3.frac (3312644689104802715161) (2664871782043305019339539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2664871782043305019339539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2664871782043305019339539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2664871782043305019339539 + (3312644689104802715161 : Int) * 9) * (2664871782043305019339539 : Int) = (299409509360583138197332 : Int) * 9 * 2664871782043305019339539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH5)) = N3.frac (299409509360583138197332) (2664871782043305019339539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2664871782043305019339539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2664871782043305019339539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299409509360583138197332 : Int) * 2664871782043305019339539 = (299409509360583138197332 : Int) * 2664871782043305019339539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH5)) = q11EdgeS004G029082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 4 1 q11EdgeS004G029082P01LogH5 q11EdgeS004G029082P01LogH4 q11EdgeS004G029082P01LogH5_exact hBridge32
theorem q11EdgeS004G029082P01LogH3_exact : hsum (q11EdgeS004G029082P01LogY ^ 2) 3 3 = q11EdgeS004G029082P01LogH3 := by
  have hBridge1 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt2 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge6 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge8 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P01LogH3 = N3.frac (93219650499371072423746653473811853741849900225) (645594692248241833828698076425181258800706248411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P01LogH4 = N3.frac (299409509360583138197332) (2664871782043305019339539) := rfl
  have hInt19 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2664871782043305019339539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (645594692248241833828698076425181258800706248411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3312644689104802715161 : Int) * (299409509360583138197332 : Int) * (645594692248241833828698076425181258800706248411 : Int) = (991837321050810448218356841643102484606150452 : Int) * 242261071094845910849049 * 2664871782043305019339539 := rfl
  have hBridge23 : ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH4) = N3.frac (991837321050810448218356841643102484606150452) (645594692248241833828698076425181258800706248411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (645594692248241833828698076425181258800706248411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (645594692248241833828698076425181258800706248411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 645594692248241833828698076425181258800706248411 + (991837321050810448218356841643102484606150452 : Int) * 7) * (645594692248241833828698076425181258800706248411 : Int) = (93219650499371072423746653473811853741849900225 : Int) * 7 * 645594692248241833828698076425181258800706248411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH4)) = N3.frac (93219650499371072423746653473811853741849900225) (645594692248241833828698076425181258800706248411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (645594692248241833828698076425181258800706248411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (645594692248241833828698076425181258800706248411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93219650499371072423746653473811853741849900225 : Int) * 645594692248241833828698076425181258800706248411 = (93219650499371072423746653473811853741849900225 : Int) * 645594692248241833828698076425181258800706248411 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH4)) = q11EdgeS004G029082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 3 2 q11EdgeS004G029082P01LogH4 q11EdgeS004G029082P01LogH3 q11EdgeS004G029082P01LogH4_exact hBridge32
theorem q11EdgeS004G029082P01LogH2_exact : hsum (q11EdgeS004G029082P01LogY ^ 2) 2 4 = q11EdgeS004G029082P01LogH2 := by
  have hBridge1 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt2 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge6 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge8 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P01LogH2 = N3.frac (157946479537941218422857658353755473371903541412543816768425673241167264) (782012308186032405779701985093166985352027038965315617788540942585555695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P01LogH3 = N3.frac (93219650499371072423746653473811853741849900225) (645594692248241833828698076425181258800706248411) := rfl
  have hInt19 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (645594692248241833828698076425181258800706248411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156402461637206481155940397018633397070405407793063123557708188517111139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3312644689104802715161 : Int) * (93219650499371072423746653473811853741849900225 : Int) * (156402461637206481155940397018633397070405407793063123557708188517111139 : Int) = (308803580146947453383452267024415260299626723896138642143496944811225 : Int) * 242261071094845910849049 * 645594692248241833828698076425181258800706248411 := rfl
  have hBridge23 : ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH3) = N3.frac (308803580146947453383452267024415260299626723896138642143496944811225) (156402461637206481155940397018633397070405407793063123557708188517111139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156402461637206481155940397018633397070405407793063123557708188517111139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (782012308186032405779701985093166985352027038965315617788540942585555695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 156402461637206481155940397018633397070405407793063123557708188517111139 + (308803580146947453383452267024415260299626723896138642143496944811225 : Int) * 5) * (782012308186032405779701985093166985352027038965315617788540942585555695 : Int) = (157946479537941218422857658353755473371903541412543816768425673241167264 : Int) * 5 * 156402461637206481155940397018633397070405407793063123557708188517111139 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH3)) = N3.frac (157946479537941218422857658353755473371903541412543816768425673241167264) (782012308186032405779701985093166985352027038965315617788540942585555695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (782012308186032405779701985093166985352027038965315617788540942585555695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (782012308186032405779701985093166985352027038965315617788540942585555695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157946479537941218422857658353755473371903541412543816768425673241167264 : Int) * 782012308186032405779701985093166985352027038965315617788540942585555695 = (157946479537941218422857658353755473371903541412543816768425673241167264 : Int) * 782012308186032405779701985093166985352027038965315617788540942585555695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH3)) = q11EdgeS004G029082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 2 3 q11EdgeS004G029082P01LogH3 q11EdgeS004G029082P01LogH2 q11EdgeS004G029082P01LogH3_exact hBridge32
theorem q11EdgeS004G029082P01LogH1_exact : hsum (q11EdgeS004G029082P01LogY ^ 2) 1 5 = q11EdgeS004G029082P01LogH1 := by
  have hBridge1 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt2 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge6 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge8 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P01LogH1 = N3.frac (63673600363437810547764583959290073606570690185242363166302941743559763591373696778188458784189) (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P01LogH2 = N3.frac (157946479537941218422857658353755473371903541412543816768425673241167264) (782012308186032405779701985093166985352027038965315617788540942585555695) := rfl
  have hInt19 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (782012308186032405779701985093166985352027038965315617788540942585555695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3312644689104802715161 : Int) * (157946479537941218422857658353755473371903541412543816768425673241167264 : Int) * (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 : Int) = (523220566604161371108365946555276588890213275330995159668740446574815244581354608428149689504 : Int) * 242261071094845910849049 * 782012308186032405779701985093166985352027038965315617788540942585555695 := rfl
  have hBridge23 : ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH2) = N3.frac (523220566604161371108365946555276588890213275330995159668740446574815244581354608428149689504) (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 + (523220566604161371108365946555276588890213275330995159668740446574815244581354608428149689504 : Int) * 3) * (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 : Int) = (63673600363437810547764583959290073606570690185242363166302941743559763591373696778188458784189 : Int) * 3 * 189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH2)) = N3.frac (63673600363437810547764583959290073606570690185242363166302941743559763591373696778188458784189) (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63673600363437810547764583959290073606570690185242363166302941743559763591373696778188458784189 : Int) * 189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 = (63673600363437810547764583959290073606570690185242363166302941743559763591373696778188458784189 : Int) * 189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH2)) = q11EdgeS004G029082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 1 4 q11EdgeS004G029082P01LogH2 q11EdgeS004G029082P01LogH1 q11EdgeS004G029082P01LogH2_exact hBridge32
theorem q11EdgeS004G029082P01LogH0_exact : hsum (q11EdgeS004G029082P01LogY ^ 2) 0 6 = q11EdgeS004G029082P01LogH0 := by
  have hBridge1 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt2 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge6 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge8 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P01LogH0 = N3.frac (46107563962961836551102224145244050664134855413411840062086536805208368049614261977165064577734923653949244942787003124) (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P01LogH1 = N3.frac (63673600363437810547764583959290073606570690185242363166302941743559763591373696778188458784189) (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055) := rfl
  have hInt19 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3312644689104802715161 : Int) * (63673600363437810547764583959290073606570690185242363166302941743559763591373696778188458784189 : Int) * (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 : Int) = (210928014080123899095005248812611707621194619549171692542157797444548216092046313456409644972691156465757948137389429 : Int) * 242261071094845910849049 * 189451139390500947529968654038204391053041430729734104019902603890954845040377026509280927284055 := rfl
  have hBridge23 : ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH1) = N3.frac (210928014080123899095005248812611707621194619549171692542157797444548216092046313456409644972691156465757948137389429) (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 + (210928014080123899095005248812611707621194619549171692542157797444548216092046313456409644972691156465757948137389429 : Int) * 1) * (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 : Int) = (46107563962961836551102224145244050664134855413411840062086536805208368049614261977165064577734923653949244942787003124 : Int) * 1 * 45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH1)) = N3.frac (46107563962961836551102224145244050664134855413411840062086536805208368049614261977165064577734923653949244942787003124) (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46107563962961836551102224145244050664134855413411840062086536805208368049614261977165064577734923653949244942787003124 : Int) * 45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 = (46107563962961836551102224145244050664134855413411840062086536805208368049614261977165064577734923653949244942787003124 : Int) * 45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P01LogY ^ 2) * q11EdgeS004G029082P01LogH1)) = q11EdgeS004G029082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 0 5 q11EdgeS004G029082P01LogH1 q11EdgeS004G029082P01LogH0 q11EdgeS004G029082P01LogH1_exact hBridge32
theorem q11EdgeS004G029082P01LogP0_exact : (q11EdgeS004G029082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P01LogP0 := by
  have hBridge1 : q11EdgeS004G029082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082P01LogP1_exact : (q11EdgeS004G029082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P01LogP1 := by
  have hBridge1 : q11EdgeS004G029082P01LogP1 = N3.frac (3312644689104802715161) (242261071094845910849049) := rfl
  have hBridge2 : q11EdgeS004G029082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt4 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge8 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge10 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3312644689104802715161 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 1 * 242261071094845910849049 := rfl
  have hBridge15 : (q11EdgeS004G029082P01LogP0 * (q11EdgeS004G029082P01LogY ^ 2)) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3312644689104802715161 : Int) * 242261071094845910849049 = (3312644689104802715161 : Int) * 242261071094845910849049 := rfl
  have hBridge19 : (q11EdgeS004G029082P01LogP0 * (q11EdgeS004G029082P01LogY ^ 2)) = q11EdgeS004G029082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 0 q11EdgeS004G029082P01LogP0 q11EdgeS004G029082P01LogP1 q11EdgeS004G029082P01LogP0_exact hBridge19
theorem q11EdgeS004G029082P01LogP2_exact : (q11EdgeS004G029082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P01LogP2 := by
  have hBridge1 : q11EdgeS004G029082P01LogP2 = N3.frac (10973614836254255036552716468963117699255921) (58690426568021984893518006947743750800064204401) := rfl
  have hBridge2 : q11EdgeS004G029082P01LogP1 = N3.frac (3312644689104802715161) (242261071094845910849049) := rfl
  have hBridge3 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt4 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge8 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge10 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge9.trans hBridge8
  have hInt11 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58690426568021984893518006947743750800064204401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3312644689104802715161 : Int) * (3312644689104802715161 : Int) * (58690426568021984893518006947743750800064204401 : Int) = (10973614836254255036552716468963117699255921 : Int) * 242261071094845910849049 * 242261071094845910849049 := rfl
  have hBridge15 : (q11EdgeS004G029082P01LogP1 * (q11EdgeS004G029082P01LogY ^ 2)) = N3.frac (10973614836254255036552716468963117699255921) (58690426568021984893518006947743750800064204401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58690426568021984893518006947743750800064204401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58690426568021984893518006947743750800064204401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10973614836254255036552716468963117699255921 : Int) * 58690426568021984893518006947743750800064204401 = (10973614836254255036552716468963117699255921 : Int) * 58690426568021984893518006947743750800064204401 := rfl
  have hBridge19 : (q11EdgeS004G029082P01LogP1 * (q11EdgeS004G029082P01LogY ^ 2)) = q11EdgeS004G029082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 1 q11EdgeS004G029082P01LogP1 q11EdgeS004G029082P01LogP2 q11EdgeS004G029082P01LogP1_exact hBridge19
theorem q11EdgeS004G029082P01LogP3_exact : (q11EdgeS004G029082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P01LogP3 := by
  have hBridge1 : q11EdgeS004G029082P01LogP3 = N3.frac (36351686907599327230458335426203589170779561273703204950205718281) (14218405603382407377812763365330308824582309799369374868882562592464649) := rfl
  have hBridge2 : q11EdgeS004G029082P01LogP2 = N3.frac (10973614836254255036552716468963117699255921) (58690426568021984893518006947743750800064204401) := rfl
  have hBridge3 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt4 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge8 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge10 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge9.trans hBridge8
  have hInt11 : (58690426568021984893518006947743750800064204401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14218405603382407377812763365330308824582309799369374868882562592464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10973614836254255036552716468963117699255921 : Int) * (3312644689104802715161 : Int) * (14218405603382407377812763365330308824582309799369374868882562592464649 : Int) = (36351686907599327230458335426203589170779561273703204950205718281 : Int) * 58690426568021984893518006947743750800064204401 * 242261071094845910849049 := rfl
  have hBridge15 : (q11EdgeS004G029082P01LogP2 * (q11EdgeS004G029082P01LogY ^ 2)) = N3.frac (36351686907599327230458335426203589170779561273703204950205718281) (14218405603382407377812763365330308824582309799369374868882562592464649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14218405603382407377812763365330308824582309799369374868882562592464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14218405603382407377812763365330308824582309799369374868882562592464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36351686907599327230458335426203589170779561273703204950205718281 : Int) * 14218405603382407377812763365330308824582309799369374868882562592464649 = (36351686907599327230458335426203589170779561273703204950205718281 : Int) * 14218405603382407377812763365330308824582309799369374868882562592464649 := rfl
  have hBridge19 : (q11EdgeS004G029082P01LogP2 * (q11EdgeS004G029082P01LogY ^ 2)) = q11EdgeS004G029082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 2 q11EdgeS004G029082P01LogP2 q11EdgeS004G029082P01LogP3 q11EdgeS004G029082P01LogP2_exact hBridge19
theorem q11EdgeS004G029082P01LogP4_exact : (q11EdgeS004G029082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P01LogP4 := by
  have hBridge1 : q11EdgeS004G029082P01LogP4 = N3.frac (120420222574459500578549869103442827030471437934544071785065945469034074690357053558241) (3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801) := rfl
  have hBridge2 : q11EdgeS004G029082P01LogP3 = N3.frac (36351686907599327230458335426203589170779561273703204950205718281) (14218405603382407377812763365330308824582309799369374868882562592464649) := rfl
  have hBridge3 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt4 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge8 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge10 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge9.trans hBridge8
  have hInt11 : (14218405603382407377812763365330308824582309799369374868882562592464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36351686907599327230458335426203589170779561273703204950205718281 : Int) * (3312644689104802715161 : Int) * (3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801 : Int) = (120420222574459500578549869103442827030471437934544071785065945469034074690357053558241 : Int) * 14218405603382407377812763365330308824582309799369374868882562592464649 * 242261071094845910849049 := rfl
  have hBridge15 : (q11EdgeS004G029082P01LogP3 * (q11EdgeS004G029082P01LogY ^ 2)) = N3.frac (120420222574459500578549869103442827030471437934544071785065945469034074690357053558241) (3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120420222574459500578549869103442827030471437934544071785065945469034074690357053558241 : Int) * 3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801 = (120420222574459500578549869103442827030471437934544071785065945469034074690357053558241 : Int) * 3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801 := rfl
  have hBridge19 : (q11EdgeS004G029082P01LogP3 * (q11EdgeS004G029082P01LogY ^ 2)) = q11EdgeS004G029082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 3 q11EdgeS004G029082P01LogP3 q11EdgeS004G029082P01LogP4 q11EdgeS004G029082P01LogP3_exact hBridge19
theorem q11EdgeS004G029082P01LogP5_exact : (q11EdgeS004G029082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P01LogP5 := by
  have hBridge1 : q11EdgeS004G029082P01LogP5 = N3.frac (398909410772101537923220952359829149215718803085783638612633566290450744579632949658972290389500553047191801) (834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249) := rfl
  have hBridge2 : q11EdgeS004G029082P01LogP4 = N3.frac (120420222574459500578549869103442827030471437934544071785065945469034074690357053558241) (3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801) := rfl
  have hBridge3 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt4 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge8 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge10 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge9.trans hBridge8
  have hInt11 : (3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120420222574459500578549869103442827030471437934544071785065945469034074690357053558241 : Int) * (3312644689104802715161 : Int) * (834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249 : Int) = (398909410772101537923220952359829149215718803085783638612633566290450744579632949658972290389500553047191801 : Int) * 3444566170736380864181248255240079837328026013267892800361865525290088091643218663805107768801 * 242261071094845910849049 := rfl
  have hBridge15 : (q11EdgeS004G029082P01LogP4 * (q11EdgeS004G029082P01LogY ^ 2)) = N3.frac (398909410772101537923220952359829149215718803085783638612633566290450744579632949658972290389500553047191801) (834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (398909410772101537923220952359829149215718803085783638612633566290450744579632949658972290389500553047191801 : Int) * 834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249 = (398909410772101537923220952359829149215718803085783638612633566290450744579632949658972290389500553047191801 : Int) * 834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249 := rfl
  have hBridge19 : (q11EdgeS004G029082P01LogP4 * (q11EdgeS004G029082P01LogY ^ 2)) = q11EdgeS004G029082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 4 q11EdgeS004G029082P01LogP4 q11EdgeS004G029082P01LogP5 q11EdgeS004G029082P01LogP4_exact hBridge19
theorem q11EdgeS004G029082P01LogP6_exact : (q11EdgeS004G029082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P01LogP6 := by
  have hBridge1 : q11EdgeS004G029082P01LogP6 = N3.frac (1321445141028128338322280880172647413054673733463437926116907142201185087311822349035678555661984273452025290153051701911137594961) (202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201) := rfl
  have hBridge2 : q11EdgeS004G029082P01LogP5 = N3.frac (398909410772101537923220952359829149215718803085783638612633566290450744579632949658972290389500553047191801) (834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249) := rfl
  have hBridge3 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hInt4 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge8 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge10 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge9.trans hBridge8
  have hInt11 : (834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (398909410772101537923220952359829149215718803085783638612633566290450744579632949658972290389500553047191801 : Int) * (3312644689104802715161 : Int) * (202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201 : Int) = (1321445141028128338322280880172647413054673733463437926116907142201185087311822349035678555661984273452025290153051701911137594961 : Int) * 834484289979667502763767616298753435572975650797503061264443254686614906064040284794702816959313318136063399902720249 * 242261071094845910849049 := rfl
  have hBridge15 : (q11EdgeS004G029082P01LogP5 * (q11EdgeS004G029082P01LogY ^ 2)) = N3.frac (1321445141028128338322280880172647413054673733463437926116907142201185087311822349035678555661984273452025290153051701911137594961) (202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1321445141028128338322280880172647413054673733463437926116907142201185087311822349035678555661984273452025290153051701911137594961 : Int) * 202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201 = (1321445141028128338322280880172647413054673733463437926116907142201185087311822349035678555661984273452025290153051701911137594961 : Int) * 202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201 := rfl
  have hBridge19 : (q11EdgeS004G029082P01LogP5 * (q11EdgeS004G029082P01LogY ^ 2)) = q11EdgeS004G029082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01LogY ^ 2) 5 q11EdgeS004G029082P01LogP5 q11EdgeS004G029082P01LogP6 q11EdgeS004G029082P01LogP5_exact hBridge19
def q11EdgeS004G029082P01LogPositive : QI := ⟨((1265921579995 : Rat) / 1099511627776), ((1265921580001 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082P01LogPositive_exact : logPos q11EdgeS004G029082P01LogArgument q11EdgeS004G029082P01LogK = q11EdgeS004G029082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082P01LogArgument q11EdgeS004G029082P01LogK q11EdgeS004G029082P01LogDown q11EdgeS004G029082P01LogUp q11EdgeS004G029082P01LogY q11EdgeS004G029082P01LogH0 q11EdgeS004G029082P01LogP6 q11EdgeS004G029082P01LogPositive
    q11EdgeS004G029082P01LogDown_exact q11EdgeS004G029082P01LogUp_exact q11EdgeS004G029082P01LogY_exact q11EdgeS004G029082P01LogH0_exact q11EdgeS004G029082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P01LogDown = N3.frac (217322327813) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G029082P01LogUp = N3.frac (869289311253) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P01LogY = N3.frac (-57555579131) (492200234757) := rfl
  have hBridge7 : q11EdgeS004G029082P01LogH0 = N3.frac (46107563962961836551102224145244050664134855413411840062086536805208368049614261977165064577734923653949244942787003124) (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695) := rfl
  have hBridge8 : q11EdgeS004G029082P01LogP6 = N3.frac (1321445141028128338322280880172647413054673733463437926116907142201185087311822349035678555661984273452025290153051701911137594961) (202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (217322327813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217322327812 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (492200234757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492200234756 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57555579131 : Int) * 1 < (0 : Int) * 492200234757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57555579130 rfl
  have hBridge16 : q11EdgeS004G029082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G029082P01LogY) = N3.frac (57555579131) (492200234757) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57555579131) (492200234757))
  have hInt18 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57555579131 : Int) * (46107563962961836551102224145244050664134855413411840062086536805208368049614261977165064577734923653949244942787003124 : Int) * (22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115 : Int) = (-2653747546207893936750052187061692795306586774401868879385737622061914160222945789252888389352547499107119427962278925981726205244 : Int) * 492200234757 * 45896635948881712652007218896431438956513660793862668369544379007763819833522215663708654932762232497483486994649613695 := rfl
  have hBridge22 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0) = N3.frac (-2653747546207893936750052187061692795306586774401868879385737622061914160222945789252888389352547499107119427962278925981726205244) (22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2653747546207893936750052187061692795306586774401868879385737622061914160222945789252888389352547499107119427962278925981726205244 : Int) * (22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115 : Int) = (-5307495092415787873500104374123385590613173548803737758771475244123828320445891578505776778705094998214238855924557851963452410488 : Int) * 1 * 22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0)) = N3.frac (-5307495092415787873500104374123385590613173548803737758771475244123828320445891578505776778705094998214238855924557851963452410488) (22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99504704558703193305129911063047895736113248362438980971312205240370094857720112651074206319670093834272036438095193169242072730301128887379260631787157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57555579131 : Int) * (1321445141028128338322280880172647413054673733463437926116907142201185087311822349035678555661984273452025290153051701911137594961 : Int) * (99504704558703193305129911063047895736113248362438980971312205240370094857720112651074206319670093834272036438095193169242072730301128887379260631787157 : Int) = (76056540381719895273131576979185137123830716495742104251928180579939377814752735281737298652683123939145584119617202330480703777006862358891 : Int) * 492200234757 * 202163057902296240015789300439656831417298812132510648475233444006486144305266830515133838030060299494933579654556753767700586115836314693201 := rfl
  have hBridge32 : ((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) = N3.frac (76056540381719895273131576979185137123830716495742104251928180579939377814752735281737298652683123939145584119617202330480703777006862358891) (99504704558703193305129911063047895736113248362438980971312205240370094857720112651074206319670093834272036438095193169242072730301128887379260631787157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (492200234757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57555579131 : Int) * (-57555579131 : Int) * (242261071094845910849049 : Int) = (3312644689104802715161 : Int) * 492200234757 * 492200234757 := rfl
  have hBridge37 : (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) = N3.frac (3312644689104802715161) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G029082P01LogY ^ 2) = (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogY) := pow_two q11EdgeS004G029082P01LogY
  have hBridge39 : (q11EdgeS004G029082P01LogY ^ 2) = N3.frac (3312644689104802715161) (242261071094845910849049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 242261071094845910849049 - (3312644689104802715161 : Int) * 1) * (242261071094845910849049 : Int) = (238948426405741108133888 : Int) * 1 * 242261071094845910849049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2)) = N3.frac (238948426405741108133888) (242261071094845910849049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (99504704558703193305129911063047895736113248362438980971312205240370094857720112651074206319670093834272036438095193169242072730301128887379260631787157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (242261071094845910849049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (98144090863701894726611962245257241518939254054041981233626492601364868319462989267847011707157865759372865278263165959893041609965617452704864386678784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (238948426405741108133888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (76056540381719895273131576979185137123830716495742104251928180579939377814752735281737298652683123939145584119617202330480703777006862358891 : Int) * 242261071094845910849049 * (98144090863701894726611962245257241518939254054041981233626492601364868319462989267847011707157865759372865278263165959893041609965617452704864386678784 : Int) = (76056540381719895273131576979185137123830716495742104251928180579939377814752735281737298652683123939145584119617202330480703777006862358891 : Int) * 99504704558703193305129911063047895736113248362438980971312205240370094857720112651074206319670093834272036438095193169242072730301128887379260631787157 * (238948426405741108133888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2))) = N3.frac (76056540381719895273131576979185137123830716495742104251928180579939377814752735281737298652683123939145584119617202330480703777006862358891) (98144090863701894726611962245257241518939254054041981233626492601364868319462989267847011707157865759372865278263165959893041609965617452704864386678784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98144090863701894726611962245257241518939254054041981233626492601364868319462989267847011707157865759372865278263165959893041609965617452704864386678784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (49072045431850947363305981122628620759469627027020990616813246300682434159731494633923505853578932879686432639131582979946520804982808726352432193339392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (76056540381719895273131576979185137123830716495742104251928180579939377814752735281737298652683123939145584119617202330480703777006862358891 : Int) * (49072045431850947363305981122628620759469627027020990616813246300682434159731494633923505853578932879686432639131582979946520804982808726352432193339392 : Int) = (76056540381719895273131576979185137123830716495742104251928180579939377814752735281737298652683123939145584119617202330480703777006862358891 : Int) * 1 * 98144090863701894726611962245257241518939254054041981233626492601364868319462989267847011707157865759372865278263165959893041609965617452704864386678784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2)))) = N3.frac (76056540381719895273131576979185137123830716495742104251928180579939377814752735281737298652683123939145584119617202330480703777006862358891) (49072045431850947363305981122628620759469627027020990616813246300682434159731494633923505853578932879686432639131582979946520804982808726352432193339392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G029082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G029082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G029082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G029082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((869289311253 : Int) * 274877906944 - (217322327813 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G029082P01LogUp - q11EdgeS004G029082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869289311252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (217322327813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (869289311252 : Int) = (1 : Int) * 1099511627776 * (217322327813 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G029082P01LogUp - q11EdgeS004G029082P01LogDown) / q11EdgeS004G029082P01LogDown) = N3.frac (1) (869289311252) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (49072045431850947363305981122628620759469627027020990616813246300682434159731494633923505853578932879686432639131582979946520804982808726352432193339392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2698962498751802104981828961744574141770829486486154483924728546537533878785232204865792821946841308382753795152237063897058644274054479949383770633666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5307495092415787873500104374123385590613173548803737758771475244123828320445891578505776778705094998214238855924557851963452410488 : Int) * 49072045431850947363305981122628620759469627027020990616813246300682434159731494633923505853578932879686432639131582979946520804982808726352432193339392 - (76056540381719895273131576979185137123830716495742104251928180579939377814752735281737298652683123939145584119617202330480703777006862358891 : Int) * 22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115) * (2698962498751802104981828961744574141770829486486154483924728546537533878785232204865792821946841308382753795152237063897058644274054479949383770633666560 : Int) = (-634108800248656104788340155466401891907729766062181992116840273818338275760165305917489911669293128555508910106245470813078167238072363761912705949447677 : Int) * 22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115 * 49072045431850947363305981122628620759469627027020990616813246300682434159731494633923505853578932879686432639131582979946520804982808726352432193339392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2))))) = N3.frac (-634108800248656104788340155466401891907729766062181992116840273818338275760165305917489911669293128555508910106245470813078167238072363761912705949447677) (2698962498751802104981828961744574141770829486486154483924728546537533878785232204865792821946841308382753795152237063897058644274054479949383770633666560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G029082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2698962498751802104981828961744574141770829486486154483924728546537533878785232204865792821946841308382753795152237063897058644274054479949383770633666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (257393121600322924135382553266961492707331608437171409981224875119927776220820637213305742449459200704837207331870752706247200419812629694879891456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-634108800248656104788340155466401891907729766062181992116840273818338275760165305917489911669293128555508910106245470813078167238072363761912705949447677 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2698962498751802104981828961744574141770829486486154483924728546537533878785232204865792821946841308382753795152237063897058644274054479949383770633666560) * (257393121600322924135382553266961492707331608437171409981224875119927776220820637213305742449459200704837207331870752706247200419812629694879891456000000000000000000000 : Int) = (296349305405141542064763245449596526310375825066070448805541568751624167038546555948196151009715670238361996352982758678100079215568910687743286418560346330689884204179 : Int) * 2698962498751802104981828961744574141770829486486154483924728546537533878785232204865792821946841308382753795152237063897058644274054479949383770633666560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2))))) + ((q11EdgeS004G029082P01LogK : Rat) * L2.lo)) = N3.frac (296349305405141542064763245449596526310375825066070448805541568751624167038546555948196151009715670238361996352982758678100079215568910687743286418560346330689884204179) (257393121600322924135382553266961492707331608437171409981224875119927776220820637213305742449459200704837207331870752706247200419812629694879891456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (49072045431850947363305981122628620759469627027020990616813246300682434159731494633923505853578932879686432639131582979946520804982808726352432193339392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5307495092415787873500104374123385590613173548803737758771475244123828320445891578505776778705094998214238855924557851963452410488 : Int) * 49072045431850947363305981122628620759469627027020990616813246300682434159731494633923505853578932879686432639131582979946520804982808726352432193339392 + (76056540381719895273131576979185137123830716495742104251928180579939377814752735281737298652683123939145584119617202330480703777006862358891 : Int) * 22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115) * (899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520 : Int) = (-211369600080096628448783655662119139480006466992853537767436214116875391965457324785955703596100675234571255490979818853306758327239828782147317029989889 : Int) * 22590334988596144418942170188082240723951338957016672356308181776751134847670687207852182523158276885724786710497496263638362197115 * 49072045431850947363305981122628620759469627027020990616813246300682434159731494633923505853578932879686432639131582979946520804982808726352432193339392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2))))) = N3.frac (-211369600080096628448783655662119139480006466992853537767436214116875391965457324785955703596100675234571255490979818853306758327239828782147317029989889) (899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869289311252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-211369600080096628448783655662119139480006466992853537767436214116875391965457324785955703596100675234571255490979818853306758327239828782147317029989889 : Int) * 869289311252 + (1 : Int) * 899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520) * (899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520 : Int) = (-211369600079061697782312135947654611012026953468930653877134375636906422365154718948071633800521254665619921497850211512739695219589599879666126304112129 : Int) * 899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520 * 869289311252 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2))))) + ((q11EdgeS004G029082P01LogUp - q11EdgeS004G029082P01LogDown) / q11EdgeS004G029082P01LogDown)) = N3.frac (-211369600079061697782312135947654611012026953468930653877134375636906422365154718948071633800521254665619921497850211512739695219589599879666126304112129) (899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G029082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85797707200107641378460851088987164235777202812390469993741625039975925406940212404435247483153066901612402443956917568749066806604209898293297152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-211369600079061697782312135947654611012026953468930653877134375636906422365154718948071633800521254665619921497850211512739695219589599879666126304112129 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520) * (85797707200107641378460851088987164235777202812390469993741625039975925406940212404435247483153066901612402443956917568749066806604209898293297152000000000000000000000 : Int) = (98783101802078500988254976947355363680709170501190123495616097953593633759773907364708816224318695555591183285231304503380434538683951669814411396088369245541684714447 : Int) * 899654166250600701660609653914858047256943162162051494641576182179177959595077401621930940648947102794251265050745687965686214758018159983127923544555520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2))))) + ((q11EdgeS004G029082P01LogUp - q11EdgeS004G029082P01LogDown) / q11EdgeS004G029082P01LogDown)) + ((q11EdgeS004G029082P01LogK : Rat) * L2.hi)) = N3.frac (98783101802078500988254976947355363680709170501190123495616097953593633759773907364708816224318695555591183285231304503380434538683951669814411396088369245541684714447) (85797707200107641378460851088987164235777202812390469993741625039975925406940212404435247483153066901612402443956917568749066806604209898293297152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (257393121600322924135382553266961492707331608437171409981224875119927776220820637213305742449459200704837207331870752706247200419812629694879891456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1265921579995 : Int) * 257393121600322924135382553266961492707331608437171409981224875119927776220820637213305742449459200704837207331870752706247200419812629694879891456000000000000000000000 ≤ (296349305405141542064763245449596526310375825066070448805541568751624167038546555948196151009715670238361996352982758678100079215568910687743286418560346330689884204179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168173051624610900873359725067634943525437901997777950115368560584397991189105809004449785158901385179826881998430038850086706981577548353458629823143366393802631675904 rfl
  have hInt115 : (296349305405141542064763245449596526310375825066070448805541568751624167038546555948196151009715670238361996352982758678100079215568910687743286418560346330689884204179 : Int) * 1099511627776 < ((1265921579995 : Int)+1) * 257393121600322924135382553266961492707331608437171409981224875119927776220820637213305742449459200704837207331870752706247200419812629694879891456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89220069975712023262022828199326549181893706439393459865856314535529785031714828208855957290557815525010325333440713856160493438235081341421261632856633606197368324095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2))))) + ((q11EdgeS004G029082P01LogK : Rat) * L2.lo))) = N3.frac (1265921579995) 1099511627776 := root129_rdn_cert (1265921579995 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85797707200107641378460851088987164235777202812390469993741625039975925406940212404435247483153066901612402443956917568749066806604209898293297152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1265921580001 : Int)-1) * 85797707200107641378460851088987164235777202812390469993741625039975925406940212404435247483153066901612402443956917568749066806604209898293297152000000000000000000000 < (98783101802078500988254976947355363680709170501190123495616097953593633759773907364708816224318695555591183285231304503380434538683951669814411396088369245541684714447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28010057835715782404699829826441675572487078499330978571312110923899183744557521494533472982161582488832374623163598876647512186666723867107388306874791242998713679871 rfl
  have hInt119 : (98783101802078500988254976947355363680709170501190123495616097953593633759773907364708816224318695555591183285231304503380434538683951669814411396088369245541684714447 : Int) * 1099511627776 ≤ (1265921580001 : Int) * 85797707200107641378460851088987164235777202812390469993741625039975925406940212404435247483153066901612402443956917568749066806604209898293297152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57787649364391858973761021262545488663290124313059491422429514116076741662382690909901774500991484412780027820793318692101554619937486031185908845125208757001286320128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2))))) + ((q11EdgeS004G029082P01LogUp - q11EdgeS004G029082P01LogDown) / q11EdgeS004G029082P01LogDown)) + ((q11EdgeS004G029082P01LogK : Rat) * L2.hi))) = N3.frac (1265921580001) 1099511627776 := root129_rup_cert (1265921580001 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G029082P01LogPositive.lo = N3.frac (1265921579995) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G029082P01LogPositive.hi = N3.frac (1265921580001) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1265921579995 : Int) * 1099511627776 = (1265921579995 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2))))) + ((q11EdgeS004G029082P01LogK : Rat) * L2.lo))) = q11EdgeS004G029082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1265921580001 : Int) * 1099511627776 = (1265921580001 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G029082P01LogY * q11EdgeS004G029082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P01LogY) * q11EdgeS004G029082P01LogP6) / ((1 : Rat) - (q11EdgeS004G029082P01LogY ^ 2))))) + ((q11EdgeS004G029082P01LogUp - q11EdgeS004G029082P01LogDown) / q11EdgeS004G029082P01LogDown)) + ((q11EdgeS004G029082P01LogK : Rat) * L2.hi))) = q11EdgeS004G029082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G029082P01LogValue : QI := ⟨((1265921579995 : Rat) / 1099511627776), ((1265921580001 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082P01LogValue_exact : logI q11EdgeS004G029082P01LogArgument = q11EdgeS004G029082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082P01LogArgument q11EdgeS004G029082P01LogK q11EdgeS004G029082P01LogPositive q11EdgeS004G029082P01LogValue q11EdgeS004G029082P01LogK_exact q11EdgeS004G029082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P01LogArgument = N3.frac (119811348022278160950529038927851931420529) (37885537238504774011359883529851506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37885537238504774011359883529851506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37885537238504774011359883529851506249999 rfl
  have hInt7 : (0 : Int) * 37885537238504774011359883529851506250000 < (119811348022278160950529038927851931420529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119811348022278160950529038927851931420528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P01LogPositive.lo = N3.frac (1265921579995) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G029082P01LogPositive.hi = N3.frac (1265921580001) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G029082P01LogValue.lo = N3.frac (1265921579995) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G029082P01LogValue.hi = N3.frac (1265921580001) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1265921579995 : Int) * 1099511627776 = (1265921579995 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G029082P01LogPositive.lo = q11EdgeS004G029082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1265921580001 : Int) * 1099511627776 = (1265921580001 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G029082P01LogPositive.hi = q11EdgeS004G029082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082P01AtanMagnitude : Rat := ((297242732374326770023 : Rat) / 177364331456250000000)
def q11EdgeS004G029082P01AtanReduced : Rat := ((177364331456250000000 : Rat) / 297242732374326770023)
def q11EdgeS004G029082P01AtanRatio : Rat := ((57485930538173229977 : Rat) / 771849796204903540046)
def q11EdgeS004G029082P01AtanDown : Rat := ((40944785741 : Rat) / 549755813888)
def q11EdgeS004G029082P01AtanUp : Rat := ((81889571483 : Rat) / 1099511627776)
def q11EdgeS004G029082P01AtanIndex : Nat := 2
theorem q11EdgeS004G029082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082P01AtanArgument = q11EdgeS004G029082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082P01AtanArgument = N3.frac (297242732374326770023) (177364331456250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177364331456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177364331456249999999 rfl
  have hInt5 : (0 : Int) * 177364331456250000000 ≤ (297242732374326770023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297242732374326770023 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P01AtanMagnitude = N3.frac (297242732374326770023) (177364331456250000000) := rfl
  have hInt8 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (297242732374326770023 : Int) * 177364331456250000000 = (297242732374326770023 : Int) * 177364331456250000000 := rfl
  have hBridge11 : q11EdgeS004G029082P01AtanArgument = q11EdgeS004G029082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082P01AtanMagnitude = q11EdgeS004G029082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G029082P01AtanMagnitude = N3.frac (297242732374326770023) (177364331456250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (177364331456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177364331456249999999 rfl
  have hInt5 : (1 : Int) * 177364331456250000000 < (297242732374326770023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119878400918076770022 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (177364331456250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (297242732374326770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (297242732374326770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 177364331456250000000 * (297242732374326770023 : Int) = (177364331456250000000 : Int) * 1 * (297242732374326770023 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082P01AtanMagnitude) = N3.frac (177364331456250000000) (297242732374326770023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082P01AtanReduced = N3.frac (177364331456250000000) (297242732374326770023) := rfl
  have hInt14 : (297242732374326770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (297242732374326770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (177364331456250000000 : Int) * 297242732374326770023 = (177364331456250000000 : Int) * 297242732374326770023 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082P01AtanMagnitude) = q11EdgeS004G029082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082P01AtanIndex_exact : atIdx q11EdgeS004G029082P01AtanReduced = q11EdgeS004G029082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G029082P01AtanReduced = N3.frac (177364331456250000000) (297242732374326770023) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (297242732374326770023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297242732374326770022 rfl
  have hInt12 : (1 : Int) * 297242732374326770023 ≤ (177364331456250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1121671919275673229977 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (297242732374326770023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297242732374326770022 rfl
  have hInt24 : (3 : Int) * 297242732374326770023 ≤ (177364331456250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 527186454527019689931 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (297242732374326770023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297242732374326770022 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (177364331456250000000 : Int) * 8 < (5 : Int) * 297242732374326770023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67299010221633850114 rfl
  have hBridge37 : q11EdgeS004G029082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G029082P01AtanIndex]
theorem q11EdgeS004G029082P01AtanRatio_exact : (q11EdgeS004G029082P01AtanReduced - (q11EdgeS004G029082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082P01AtanReduced * ((q11EdgeS004G029082P01AtanIndex : Rat) / 4)) = q11EdgeS004G029082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G029082P01AtanReduced = N3.frac (177364331456250000000) (297242732374326770023) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G029082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G029082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (297242732374326770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (594485464748653540046 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((177364331456250000000 : Int) * 2 - (1 : Int) * 297242732374326770023) * (594485464748653540046 : Int) = (57485930538173229977 : Int) * 297242732374326770023 * 2 := rfl
  have hBridge16 : (q11EdgeS004G029082P01AtanReduced - ((q11EdgeS004G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (57485930538173229977) (594485464748653540046) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (297242732374326770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (297242732374326770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (177364331456250000000 : Int) * (1 : Int) * (297242732374326770023 : Int) = (88682165728125000000 : Int) * 297242732374326770023 * 2 := rfl
  have hBridge22 : (q11EdgeS004G029082P01AtanReduced * ((q11EdgeS004G029082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (88682165728125000000) (297242732374326770023) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (297242732374326770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297242732374326770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 297242732374326770023 + (88682165728125000000 : Int) * 1) * (297242732374326770023 : Int) = (385924898102451770023 : Int) * 1 * 297242732374326770023 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082P01AtanReduced * ((q11EdgeS004G029082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (385924898102451770023) (297242732374326770023) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (594485464748653540046 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (297242732374326770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (771849796204903540046 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (385924898102451770023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57485930538173229977 : Int) * 297242732374326770023 * (771849796204903540046 : Int) = (57485930538173229977 : Int) * 594485464748653540046 * (385924898102451770023 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P01AtanReduced - ((q11EdgeS004G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P01AtanReduced * ((q11EdgeS004G029082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57485930538173229977) (771849796204903540046) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082P01AtanRatio = N3.frac (57485930538173229977) (771849796204903540046) := rfl
  have hInt35 : (771849796204903540046 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (771849796204903540046 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57485930538173229977 : Int) * 771849796204903540046 = (57485930538173229977 : Int) * 771849796204903540046 := rfl
  have hBridge38 : ((q11EdgeS004G029082P01AtanReduced - ((q11EdgeS004G029082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P01AtanReduced * ((q11EdgeS004G029082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082P01AtanDown_exact : rdn q11EdgeS004G029082P01AtanRatio = q11EdgeS004G029082P01AtanDown := by
  have hBridge1 : q11EdgeS004G029082P01AtanRatio = N3.frac (57485930538173229977) (771849796204903540046) := rfl
  have hInt2 : 0 < (771849796204903540046 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81889571482 : Int) * 771849796204903540046 ≤ (57485930538173229977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556335035967102472980 rfl
  have hInt4 : (57485930538173229977 : Int) * 1099511627776 < ((81889571482 : Int)+1) * 771849796204903540046 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215514760237801067065 rfl
  have hBridge5 : (rdn q11EdgeS004G029082P01AtanRatio) = N3.frac (81889571482) 1099511627776 := root129_rdn_cert (81889571482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81889571482 : Int) * 549755813888 = (40944785741 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082P01AtanRatio) = q11EdgeS004G029082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082P01AtanUp_exact : rup q11EdgeS004G029082P01AtanRatio = q11EdgeS004G029082P01AtanUp := by
  have hBridge1 : q11EdgeS004G029082P01AtanRatio = N3.frac (57485930538173229977) (771849796204903540046) := rfl
  have hInt2 : 0 < (771849796204903540046 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81889571483 : Int)-1) * 771849796204903540046 < (57485930538173229977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556335035967102472979 rfl
  have hInt4 : (57485930538173229977 : Int) * 1099511627776 ≤ (81889571483 : Int) * 771849796204903540046 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215514760237801067066 rfl
  have hBridge5 : (rup q11EdgeS004G029082P01AtanRatio) = N3.frac (81889571483) 1099511627776 := root129_rup_cert (81889571483 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P01AtanUp = N3.frac (81889571483) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81889571483 : Int) * 1099511627776 = (81889571483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082P01AtanRatio) = q11EdgeS004G029082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082P01AtanH0 : Rat := ((8721686304269501302821031698075409632908802993366815903741247048762521665109838163903618141478807807363193502147017743917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G029082P01AtanH1 : Rat := ((9605025567643930485793181074947460957471843340492791748610551849618818408413793453666722780815003 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G029082P01AtanH2 : Rat := ((19056164238827121254594386773899398313427538813228873714121519979076311517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G029082P01AtanH3 : Rat := ((9004203807907385600882711736069199937217789660079 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G029082P01AtanH4 : Rat := ((3309457724625842658170255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G029082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P01AtanP1 : Rat := ((1676475479376396919081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G029082P01AtanP2 : Rat := ((2810570032950319851562562070291668861884561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G029082P01AtanP3 : Rat := ((4711851743311323157615440190121118831917917363854929471880208441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G029082P01AtanP4 : Rat := ((7899303910118362016135958476077174011912725021817703754918538199395575120492490162721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G029082P01AtanP5 : Rat := ((13242989309455527562349984720225380721402133528020190443278477133584797188992833893187945063004884759779401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G029082P01AtanP6 : Rat := ((22201546850945955174790073275536538513810266409485624953473479951330018332533440463646826999309936511995494281442496321607650481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G029082P01AtanH6_exact : hsum (-q11EdgeS004G029082P01AtanDown ^ 2) 6 0 = q11EdgeS004G029082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge8 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (-1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082P01AtanH5_exact : hsum (-q11EdgeS004G029082P01AtanDown ^ 2) 5 1 = q11EdgeS004G029082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge8 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (-1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1676475479376396919081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH6)) = q11EdgeS004G029082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P01AtanDown ^ 2) 5 0 q11EdgeS004G029082P01AtanH6 q11EdgeS004G029082P01AtanH5 q11EdgeS004G029082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6becc78b8c92c140 : q11EdgeS004G029082P01AtanH4 = N3.frac (3309457724625842658170255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanH4_exact : hsum (-q11EdgeS004G029082P01AtanDown ^ 2) 4 2 = q11EdgeS004G029082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge8 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (-1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P01AtanH4 = N3.frac (3309457724625842658170255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6becc78b8c92c140
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1676475479376396919081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1676475479376396919081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH5) = N3.frac (-1676475479376396919081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1676475479376396919081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309457724625842658170255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH5)) = N3.frac (3309457724625842658170255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309457724625842658170255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309457724625842658170255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH5)) = q11EdgeS004G029082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P01AtanDown ^ 2) 4 1 q11EdgeS004G029082P01AtanH5 q11EdgeS004G029082P01AtanH4 q11EdgeS004G029082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a40063f44d7bc10 : q11EdgeS004G029082P01AtanH3 = N3.frac (9004203807907385600882711736069199937217789660079) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanH3_exact : hsum (-q11EdgeS004G029082P01AtanDown ^ 2) 3 3 = q11EdgeS004G029082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge8 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (-1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P01AtanH3 = N3.frac (9004203807907385600882711736069199937217789660079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a40063f44d7bc10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P01AtanH4 = N3.frac (3309457724625842658170255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6becc78b8c92c140
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1676475479376396919081 : Int) * (3309457724625842658170255 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5548224725368029357512595194685892414756135655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH4) = N3.frac (-5548224725368029357512595194685892414756135655) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5548224725368029357512595194685892414756135655 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9004203807907385600882711736069199937217789660079 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH4)) = N3.frac (9004203807907385600882711736069199937217789660079) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9004203807907385600882711736069199937217789660079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9004203807907385600882711736069199937217789660079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH4)) = q11EdgeS004G029082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P01AtanDown ^ 2) 3 2 q11EdgeS004G029082P01AtanH4 q11EdgeS004G029082P01AtanH3 q11EdgeS004G029082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c8e6b78d92280737 : q11EdgeS004G029082P01AtanH2 = N3.frac (19056164238827121254594386773899398313427538813228873714121519979076311517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanH2_exact : hsum (-q11EdgeS004G029082P01AtanDown ^ 2) 2 4 = q11EdgeS004G029082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge8 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (-1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P01AtanH2 = N3.frac (19056164238827121254594386773899398313427538813228873714121519979076311517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8e6b78d92280737
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P01AtanH3 = N3.frac (9004203807907385600882711736069199937217789660079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a40063f44d7bc10
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1676475479376396919081 : Int) * (9004203807907385600882711736069199937217789660079 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-15095326895264312834951295266503248153387051525487563357799433859067399 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH3) = N3.frac (-15095326895264312834951295266503248153387051525487563357799433859067399) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-15095326895264312834951295266503248153387051525487563357799433859067399 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19056164238827121254594386773899398313427538813228873714121519979076311517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH3)) = N3.frac (19056164238827121254594386773899398313427538813228873714121519979076311517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19056164238827121254594386773899398313427538813228873714121519979076311517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19056164238827121254594386773899398313427538813228873714121519979076311517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH3)) = q11EdgeS004G029082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P01AtanDown ^ 2) 2 3 q11EdgeS004G029082P01AtanH3 q11EdgeS004G029082P01AtanH2 q11EdgeS004G029082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_731f433bd95c87aa : q11EdgeS004G029082P01AtanH1 = N3.frac (9605025567643930485793181074947460957471843340492791748610551849618818408413793453666722780815003) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanH1_exact : hsum (-q11EdgeS004G029082P01AtanDown ^ 2) 1 5 = q11EdgeS004G029082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge8 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (-1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P01AtanH1 = N3.frac (9605025567643930485793181074947460957471843340492791748610551849618818408413793453666722780815003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_731f433bd95c87aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P01AtanH2 = N3.frac (19056164238827121254594386773899398313427538813228873714121519979076311517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c8e6b78d92280737
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1676475479376396919081 : Int) * (19056164238827121254594386773899398313427538813228873714121519979076311517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-31947192077363050012483263434697997083327453733512740798952279422836995010580902882188197355877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH2) = N3.frac (-31947192077363050012483263434697997083327453733512740798952279422836995010580902882188197355877) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-31947192077363050012483263434697997083327453733512740798952279422836995010580902882188197355877 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9605025567643930485793181074947460957471843340492791748610551849618818408413793453666722780815003 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH2)) = N3.frac (9605025567643930485793181074947460957471843340492791748610551849618818408413793453666722780815003) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9605025567643930485793181074947460957471843340492791748610551849618818408413793453666722780815003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9605025567643930485793181074947460957471843340492791748610551849618818408413793453666722780815003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH2)) = q11EdgeS004G029082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P01AtanDown ^ 2) 1 4 q11EdgeS004G029082P01AtanH2 q11EdgeS004G029082P01AtanH1 q11EdgeS004G029082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cef06a8f4e871af6 : q11EdgeS004G029082P01AtanH0 = N3.frac (8721686304269501302821031698075409632908802993366815903741247048762521665109838163903618141478807807363193502147017743917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanH0_exact : hsum (-q11EdgeS004G029082P01AtanDown ^ 2) 0 6 = q11EdgeS004G029082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge8 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (-1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P01AtanH0 = N3.frac (8721686304269501302821031698075409632908802993366815903741247048762521665109838163903618141478807807363193502147017743917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cef06a8f4e871af6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P01AtanH1 = N3.frac (9605025567643930485793181074947460957471843340492791748610551849618818408413793453666722780815003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_731f433bd95c87aa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1676475479376396919081 : Int) * (9605025567643930485793181074947460957471843340492791748610551849618818408413793453666722780815003 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-16102589842938407293968234532438164505679987251601549342966496563009594937383261283609543204471085142084320983421772243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH1) = N3.frac (-16102589842938407293968234532438164505679987251601549342966496563009594937383261283609543204471085142084320983421772243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-16102589842938407293968234532438164505679987251601549342966496563009594937383261283609543204471085142084320983421772243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8721686304269501302821031698075409632908802993366815903741247048762521665109838163903618141478807807363193502147017743917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH1)) = N3.frac (8721686304269501302821031698075409632908802993366815903741247048762521665109838163903618141478807807363193502147017743917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8721686304269501302821031698075409632908802993366815903741247048762521665109838163903618141478807807363193502147017743917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8721686304269501302821031698075409632908802993366815903741247048762521665109838163903618141478807807363193502147017743917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P01AtanDown ^ 2)) * q11EdgeS004G029082P01AtanH1)) = q11EdgeS004G029082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P01AtanDown ^ 2) 0 5 q11EdgeS004G029082P01AtanH1 q11EdgeS004G029082P01AtanH0 q11EdgeS004G029082P01AtanH1_exact hBridge33
theorem q11EdgeS004G029082P01AtanP0_exact : (q11EdgeS004G029082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G029082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e887fcaf892f5705 : q11EdgeS004G029082P01AtanP1 = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanP1_exact : (q11EdgeS004G029082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G029082P01AtanP1 = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e887fcaf892f5705
  have hBridge2 : q11EdgeS004G029082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge10 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1676475479376396919081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P01AtanP0 * (q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1676475479376396919081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1676475479376396919081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P01AtanP0 * (q11EdgeS004G029082P01AtanDown ^ 2)) = q11EdgeS004G029082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01AtanDown ^ 2) 0 q11EdgeS004G029082P01AtanP0 q11EdgeS004G029082P01AtanP1 q11EdgeS004G029082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_853227e76e670878 : q11EdgeS004G029082P01AtanP2 = N3.frac (2810570032950319851562562070291668861884561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanP2_exact : (q11EdgeS004G029082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G029082P01AtanP2 = N3.frac (2810570032950319851562562070291668861884561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_853227e76e670878
  have hBridge2 : q11EdgeS004G029082P01AtanP1 = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e887fcaf892f5705
  have hBridge3 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge10 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1676475479376396919081 : Int) * (1676475479376396919081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2810570032950319851562562070291668861884561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P01AtanP1 * (q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (2810570032950319851562562070291668861884561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2810570032950319851562562070291668861884561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2810570032950319851562562070291668861884561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P01AtanP1 * (q11EdgeS004G029082P01AtanDown ^ 2)) = q11EdgeS004G029082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01AtanDown ^ 2) 1 q11EdgeS004G029082P01AtanP1 q11EdgeS004G029082P01AtanP2 q11EdgeS004G029082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6b8f4f3687d90c00 : q11EdgeS004G029082P01AtanP3 = N3.frac (4711851743311323157615440190121118831917917363854929471880208441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanP3_exact : (q11EdgeS004G029082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G029082P01AtanP3 = N3.frac (4711851743311323157615440190121118831917917363854929471880208441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6b8f4f3687d90c00
  have hBridge2 : q11EdgeS004G029082P01AtanP2 = N3.frac (2810570032950319851562562070291668861884561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_853227e76e670878
  have hBridge3 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge10 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2810570032950319851562562070291668861884561 : Int) * (1676475479376396919081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4711851743311323157615440190121118831917917363854929471880208441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P01AtanP2 * (q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (4711851743311323157615440190121118831917917363854929471880208441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4711851743311323157615440190121118831917917363854929471880208441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4711851743311323157615440190121118831917917363854929471880208441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P01AtanP2 * (q11EdgeS004G029082P01AtanDown ^ 2)) = q11EdgeS004G029082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01AtanDown ^ 2) 2 q11EdgeS004G029082P01AtanP2 q11EdgeS004G029082P01AtanP3 q11EdgeS004G029082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ae4d86c3f28bc43e : q11EdgeS004G029082P01AtanP4 = N3.frac (7899303910118362016135958476077174011912725021817703754918538199395575120492490162721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanP4_exact : (q11EdgeS004G029082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G029082P01AtanP4 = N3.frac (7899303910118362016135958476077174011912725021817703754918538199395575120492490162721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ae4d86c3f28bc43e
  have hBridge2 : q11EdgeS004G029082P01AtanP3 = N3.frac (4711851743311323157615440190121118831917917363854929471880208441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6b8f4f3687d90c00
  have hBridge3 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge10 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4711851743311323157615440190121118831917917363854929471880208441 : Int) * (1676475479376396919081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7899303910118362016135958476077174011912725021817703754918538199395575120492490162721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P01AtanP3 * (q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (7899303910118362016135958476077174011912725021817703754918538199395575120492490162721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7899303910118362016135958476077174011912725021817703754918538199395575120492490162721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7899303910118362016135958476077174011912725021817703754918538199395575120492490162721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P01AtanP3 * (q11EdgeS004G029082P01AtanDown ^ 2)) = q11EdgeS004G029082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01AtanDown ^ 2) 3 q11EdgeS004G029082P01AtanP3 q11EdgeS004G029082P01AtanP4 q11EdgeS004G029082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e26209c60b33e854 : q11EdgeS004G029082P01AtanP5 = N3.frac (13242989309455527562349984720225380721402133528020190443278477133584797188992833893187945063004884759779401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanP5_exact : (q11EdgeS004G029082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G029082P01AtanP5 = N3.frac (13242989309455527562349984720225380721402133528020190443278477133584797188992833893187945063004884759779401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e26209c60b33e854
  have hBridge2 : q11EdgeS004G029082P01AtanP4 = N3.frac (7899303910118362016135958476077174011912725021817703754918538199395575120492490162721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ae4d86c3f28bc43e
  have hBridge3 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge10 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7899303910118362016135958476077174011912725021817703754918538199395575120492490162721 : Int) * (1676475479376396919081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13242989309455527562349984720225380721402133528020190443278477133584797188992833893187945063004884759779401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P01AtanP4 * (q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (13242989309455527562349984720225380721402133528020190443278477133584797188992833893187945063004884759779401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13242989309455527562349984720225380721402133528020190443278477133584797188992833893187945063004884759779401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13242989309455527562349984720225380721402133528020190443278477133584797188992833893187945063004884759779401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P01AtanP4 * (q11EdgeS004G029082P01AtanDown ^ 2)) = q11EdgeS004G029082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01AtanDown ^ 2) 4 q11EdgeS004G029082P01AtanP4 q11EdgeS004G029082P01AtanP5 q11EdgeS004G029082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d018311012248057 : q11EdgeS004G029082P01AtanP6 = N3.frac (22201546850945955174790073275536538513810266409485624953473479951330018332533440463646826999309936511995494281442496321607650481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanP6_exact : (q11EdgeS004G029082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G029082P01AtanP6 = N3.frac (22201546850945955174790073275536538513810266409485624953473479951330018332533440463646826999309936511995494281442496321607650481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d018311012248057
  have hBridge2 : q11EdgeS004G029082P01AtanP5 = N3.frac (13242989309455527562349984720225380721402133528020190443278477133584797188992833893187945063004884759779401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e26209c60b33e854
  have hBridge3 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (40944785741 : Int) * (40944785741 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1676475479376396919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P01AtanDown ^ 2) = (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanDown) := pow_two q11EdgeS004G029082P01AtanDown
  have hBridge10 : (q11EdgeS004G029082P01AtanDown ^ 2) = N3.frac (1676475479376396919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13242989309455527562349984720225380721402133528020190443278477133584797188992833893187945063004884759779401 : Int) * (1676475479376396919081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22201546850945955174790073275536538513810266409485624953473479951330018332533440463646826999309936511995494281442496321607650481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P01AtanP5 * (q11EdgeS004G029082P01AtanDown ^ 2)) = N3.frac (22201546850945955174790073275536538513810266409485624953473479951330018332533440463646826999309936511995494281442496321607650481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22201546850945955174790073275536538513810266409485624953473479951330018332533440463646826999309936511995494281442496321607650481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22201546850945955174790073275536538513810266409485624953473479951330018332533440463646826999309936511995494281442496321607650481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P01AtanP5 * (q11EdgeS004G029082P01AtanDown ^ 2)) = q11EdgeS004G029082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P01AtanDown ^ 2) 5 q11EdgeS004G029082P01AtanP5 q11EdgeS004G029082P01AtanP6 q11EdgeS004G029082P01AtanP5_exact hBridge19
def q11EdgeS004G029082P01AtanSeries : QI := ⟨((1403078853311874732155388493066576968434478496642018086228642547758302315398919778142659226773920193967572246777982320309695597294495648262450786976678141019 : Rat) / (45045 * 2 ^ 507)), ((1403078853329046457011516522027482768058056020774331011550739757981010915616871501263336635099507050353116589813352478760133824356106353354537311208432870309 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G029082P01AtanShifted : QI := ⟨((968339084713657704240652927360823238170096582258769655338792493252128815720970435643481300341997938863028717456426111959232267300212905530657999879953868280061222157631339 : Rat) / (4295825958251953125 * 2 ^ 507)), ((193667816943059065507764252723604487160615858290565683833604404646101839298112599571460377742722575762929918494392277361702191593844728510747166777459751268581121832710993 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G029082P01AtanPositive : QI := ⟨((371795390538886660321653926667640592354262872518319241896077781063678852942724843119179415902294205279225277452820932951047545111715137099777827655611902641171927965437103 : Rat) / (859165191650390625 * 2 ^ 507)), ((1858976952696070924915437596056137127088302450807481096589134953910300637514605624225482459561494692258679690338039619338333658090777703246979801345530707880647824655696021 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G029082P01AtanValue : QI := ⟨((1135584229063 : Rat) / 1099511627776), ((1135584229065 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_51dd708f730bd49a : q11EdgeS004G029082P01AtanSeries.lo = N3.frac (1403078853311874732155388493066576968434478496642018086228642547758302315398919778142659226773920193967572246777982320309695597294495648262450786976678141019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28c537bf2fe90666 : q11EdgeS004G029082P01AtanSeries.hi = N3.frac (1403078853329046457011516522027482768058056020774331011550739757981010915616871501263336635099507050353116589813352478760133824356106353354537311208432870309) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanSeries_exact : atser q11EdgeS004G029082P01AtanRatio = q11EdgeS004G029082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082P01AtanRatio q11EdgeS004G029082P01AtanDown q11EdgeS004G029082P01AtanUp q11EdgeS004G029082P01AtanH0 q11EdgeS004G029082P01AtanP6 q11EdgeS004G029082P01AtanSeries
    q11EdgeS004G029082P01AtanDown_exact q11EdgeS004G029082P01AtanUp_exact q11EdgeS004G029082P01AtanH0_exact q11EdgeS004G029082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P01AtanDown = N3.frac (40944785741) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082P01AtanUp = N3.frac (81889571483) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P01AtanH0 = N3.frac (8721686304269501302821031698075409632908802993366815903741247048762521665109838163903618141478807807363193502147017743917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_cef06a8f4e871af6
  have hBridge7 : q11EdgeS004G029082P01AtanP6 = N3.frac (22201546850945955174790073275536538513810266409485624953473479951330018332533440463646826999309936511995494281442496321607650481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d018311012248057
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (40944785741 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40944785741 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G029082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (40944785741 : Int) * (8721686304269501302821031698075409632908802993366815903741247048762521665109838163903618141478807807363193502147017743917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (357107577028528864364927501746267049480258401156183721398076640715730028768792878852218484977530410564603960114933065006806771087497 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanH0) = N3.frac (357107577028528864364927501746267049480258401156183721398076640715730028768792878852218484977530410564603960114933065006806771087497) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (40944785741 : Int) * (22201546850945955174790073275536538513810266409485624953473479951330018332533440463646826999309936511995494281442496321607650481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (909037578930755397802369754920533626264755927662518283739454730332866708607183809501599030981239305335968389711053764300405877610960591421 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanP6) = N3.frac (909037578930755397802369754920533626264755927662518283739454730332866708607183809501599030981239305335968389711053764300405877610960591421) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (909037578930755397802369754920533626264755927662518283739454730332866708607183809501599030981239305335968389711053764300405877610960591421 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (909037578930755397802369754920533626264755927662518283739454730332866708607183809501599030981239305335968389711053764300405877610960591421 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanP6) / (13 : Rat)) = N3.frac (909037578930755397802369754920533626264755927662518283739454730332866708607183809501599030981239305335968389711053764300405877610960591421) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((357107577028528864364927501746267049480258401156183721398076640715730028768792878852218484977530410564603960114933065006806771087497 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (909037578930755397802369754920533626264755927662518283739454730332866708607183809501599030981239305335968389711053764300405877610960591421 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1403078853311874732155388493066576968434478496642018086228642547758302315398919778142659226773920193967572246777982320309695597294495648262450786976678141019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanH0) - ((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanP6) / (13 : Rat))) = N3.frac (1403078853311874732155388493066576968434478496642018086228642547758302315398919778142659226773920193967572246777982320309695597294495648262450786976678141019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((357107577028528864364927501746267049480258401156183721398076640715730028768792878852218484977530410564603960114933065006806771087497 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (909037578930755397802369754920533626264755927662518283739454730332866708607183809501599030981239305335968389711053764300405877610960591421 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1403078853311881031785810483201483738856880095940048100987221249010008629820200984908949874557720040048856946766368298570636294897082250075182630933576688549 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanH0) + ((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanP6) / (13 : Rat))) = N3.frac (1403078853311881031785810483201483738856880095940048100987221249010008629820200984908949874557720040048856946766368298570636294897082250075182630933576688549) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81889571483 : Int) * 549755813888 - (40944785741 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G029082P01AtanUp - q11EdgeS004G029082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1403078853311881031785810483201483738856880095940048100987221249010008629820200984908949874557720040048856946766368298570636294897082250075182630933576688549 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1403078853329046457011516522027482768058056020774331011550739757981010915616871501263336635099507050353116589813352478760133824356106353354537311208432870309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanH0) + ((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P01AtanUp - q11EdgeS004G029082P01AtanDown)) = N3.frac (1403078853329046457011516522027482768058056020774331011550739757981010915616871501263336635099507050353116589813352478760133824356106353354537311208432870309) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G029082P01AtanSeries.lo = N3.frac (1403078853311874732155388493066576968434478496642018086228642547758302315398919778142659226773920193967572246777982320309695597294495648262450786976678141019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51dd708f730bd49a
  have hBridge52 : q11EdgeS004G029082P01AtanSeries.hi = N3.frac (1403078853329046457011516522027482768058056020774331011550739757981010915616871501263336635099507050353116589813352478760133824356106353354537311208432870309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28c537bf2fe90666
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1403078853311874732155388493066576968434478496642018086228642547758302315398919778142659226773920193967572246777982320309695597294495648262450786976678141019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1403078853311874732155388493066576968434478496642018086228642547758302315398919778142659226773920193967572246777982320309695597294495648262450786976678141019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanH0) - ((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanP6) / (13 : Rat))) = q11EdgeS004G029082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1403078853329046457011516522027482768058056020774331011550739757981010915616871501263336635099507050353116589813352478760133824356106353354537311208432870309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1403078853329046457011516522027482768058056020774331011550739757981010915616871501263336635099507050353116589813352478760133824356106353354537311208432870309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanH0) + ((q11EdgeS004G029082P01AtanDown * q11EdgeS004G029082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P01AtanUp - q11EdgeS004G029082P01AtanDown)) = q11EdgeS004G029082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e80311e335f36d06 : q11EdgeS004G029082P01AtanShifted.lo = N3.frac (968339084713657704240652927360823238170096582258769655338792493252128815720970435643481300341997938863028717456426111959232267300212905530657999879953868280061222157631339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62d75dafeb8278d8 : q11EdgeS004G029082P01AtanShifted.hi = N3.frac (193667816943059065507764252723604487160615858290565683833604404646101839298112599571460377742722575762929918494392277361702191593844728510747166777459751268581121832710993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanShifted_exact : atanS q11EdgeS004G029082P01AtanReduced = q11EdgeS004G029082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082P01AtanReduced q11EdgeS004G029082P01AtanRatio q11EdgeS004G029082P01AtanIndex q11EdgeS004G029082P01AtanSeries q11EdgeS004G029082P01AtanShifted
    q11EdgeS004G029082P01AtanIndex_exact q11EdgeS004G029082P01AtanRatio_exact q11EdgeS004G029082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082P01AtanSeries.lo = N3.frac (1403078853311874732155388493066576968434478496642018086228642547758302315398919778142659226773920193967572246777982320309695597294495648262450786976678141019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_51dd708f730bd49a
  have hBridge9 : q11EdgeS004G029082P01AtanSeries.hi = N3.frac (1403078853329046457011516522027482768058056020774331011550739757981010915616871501263336635099507050353116589813352478760133824356106353354537311208432870309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28c537bf2fe90666
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1403078853311874732155388493066576968434478496642018086228642547758302315398919778142659226773920193967572246777982320309695597294495648262450786976678141019 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (968339084713657704240652927360823238170096582258769655338792493252128815720970435643481300341997938863028717456426111959232267300212905530657999879953868280061222157631339 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G029082P01AtanSeries.lo) = N3.frac (968339084713657704240652927360823238170096582258769655338792493252128815720970435643481300341997938863028717456426111959232267300212905530657999879953868280061222157631339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1403078853329046457011516522027482768058056020774331011550739757981010915616871501263336635099507050353116589813352478760133824356106353354537311208432870309 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (193667816943059065507764252723604487160615858290565683833604404646101839298112599571460377742722575762929918494392277361702191593844728510747166777459751268581121832710993 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G029082P01AtanSeries.hi) = N3.frac (193667816943059065507764252723604487160615858290565683833604404646101839298112599571460377742722575762929918494392277361702191593844728510747166777459751268581121832710993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082P01AtanShifted.lo = N3.frac (968339084713657704240652927360823238170096582258769655338792493252128815720970435643481300341997938863028717456426111959232267300212905530657999879953868280061222157631339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e80311e335f36d06
  have hBridge21 : q11EdgeS004G029082P01AtanShifted.hi = N3.frac (193667816943059065507764252723604487160615858290565683833604404646101839298112599571460377742722575762929918494392277361702191593844728510747166777459751268581121832710993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62d75dafeb8278d8
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (968339084713657704240652927360823238170096582258769655338792493252128815720970435643481300341997938863028717456426111959232267300212905530657999879953868280061222157631339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (968339084713657704240652927360823238170096582258769655338792493252128815720970435643481300341997938863028717456426111959232267300212905530657999879953868280061222157631339 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G029082P01AtanSeries.lo) = q11EdgeS004G029082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (193667816943059065507764252723604487160615858290565683833604404646101839298112599571460377742722575762929918494392277361702191593844728510747166777459751268581121832710993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (193667816943059065507764252723604487160615858290565683833604404646101839298112599571460377742722575762929918494392277361702191593844728510747166777459751268581121832710993 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G029082P01AtanSeries.hi) = q11EdgeS004G029082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ef80b4f8ff6a9ee5 : q11EdgeS004G029082P01AtanPositive.lo = N3.frac (371795390538886660321653926667640592354262872518319241896077781063678852942724843119179415902294205279225277452820932951047545111715137099777827655611902641171927965437103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a6b17ab73752f33 : q11EdgeS004G029082P01AtanPositive.hi = N3.frac (1858976952696070924915437596056137127088302450807481096589134953910300637514605624225482459561494692258679690338039619338333658090777703246979801345530707880647824655696021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P01AtanPositive_exact : atanP q11EdgeS004G029082P01AtanMagnitude = q11EdgeS004G029082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082P01AtanMagnitude q11EdgeS004G029082P01AtanReduced q11EdgeS004G029082P01AtanShifted q11EdgeS004G029082P01AtanPositive
    q11EdgeS004G029082P01AtanReduced_exact q11EdgeS004G029082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P01AtanMagnitude = N3.frac (297242732374326770023) (177364331456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177364331456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177364331456249999999 rfl
  have hInt7 : (1 : Int) * 177364331456250000000 < (297242732374326770023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119878400918076770022 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082P01AtanShifted.lo = N3.frac (968339084713657704240652927360823238170096582258769655338792493252128815720970435643481300341997938863028717456426111959232267300212905530657999879953868280061222157631339) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e80311e335f36d06
  have hBridge24 : q11EdgeS004G029082P01AtanShifted.hi = N3.frac (193667816943059065507764252723604487160615858290565683833604404646101839298112599571460377742722575762929918494392277361702191593844728510747166777459751268581121832710993) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62d75dafeb8278d8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (193667816943059065507764252723604487160615858290565683833604404646101839298112599571460377742722575762929918494392277361702191593844728510747166777459751268581121832710993 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (371795390538886660321653926667640592354262872518319241896077781063678852942724843119179415902294205279225277452820932951047545111715137099777827655611902641171927965437103 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P01AtanShifted.hi) = N3.frac (371795390538886660321653926667640592354262872518319241896077781063678852942724843119179415902294205279225277452820932951047545111715137099777827655611902641171927965437103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (968339084713657704240652927360823238170096582258769655338792493252128815720970435643481300341997938863028717456426111959232267300212905530657999879953868280061222157631339 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1858976952696070924915437596056137127088302450807481096589134953910300637514605624225482459561494692258679690338039619338333658090777703246979801345530707880647824655696021 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P01AtanShifted.lo) = N3.frac (1858976952696070924915437596056137127088302450807481096589134953910300637514605624225482459561494692258679690338039619338333658090777703246979801345530707880647824655696021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082P01AtanPositive.lo = N3.frac (371795390538886660321653926667640592354262872518319241896077781063678852942724843119179415902294205279225277452820932951047545111715137099777827655611902641171927965437103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef80b4f8ff6a9ee5
  have hBridge46 : q11EdgeS004G029082P01AtanPositive.hi = N3.frac (1858976952696070924915437596056137127088302450807481096589134953910300637514605624225482459561494692258679690338039619338333658090777703246979801345530707880647824655696021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a6b17ab73752f33
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (371795390538886660321653926667640592354262872518319241896077781063678852942724843119179415902294205279225277452820932951047545111715137099777827655611902641171927965437103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (371795390538886660321653926667640592354262872518319241896077781063678852942724843119179415902294205279225277452820932951047545111715137099777827655611902641171927965437103 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P01AtanShifted.hi) = q11EdgeS004G029082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1858976952696070924915437596056137127088302450807481096589134953910300637514605624225482459561494692258679690338039619338333658090777703246979801345530707880647824655696021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1858976952696070924915437596056137127088302450807481096589134953910300637514605624225482459561494692258679690338039619338333658090777703246979801345530707880647824655696021 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P01AtanShifted.lo) = q11EdgeS004G029082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082P01AtanValue_exact : atanI q11EdgeS004G029082P01AtanArgument = q11EdgeS004G029082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082P01AtanArgument q11EdgeS004G029082P01AtanMagnitude q11EdgeS004G029082P01AtanPositive q11EdgeS004G029082P01AtanValue
    q11EdgeS004G029082P01AtanMagnitude_exact q11EdgeS004G029082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P01AtanArgument = N3.frac (297242732374326770023) (177364331456250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (177364331456250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177364331456249999999 rfl
  have hInt7 : (0 : Int) * 177364331456250000000 ≤ (297242732374326770023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297242732374326770023 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P01AtanPositive.lo = N3.frac (371795390538886660321653926667640592354262872518319241896077781063678852942724843119179415902294205279225277452820932951047545111715137099777827655611902641171927965437103) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef80b4f8ff6a9ee5
  have hBridge10 : q11EdgeS004G029082P01AtanPositive.hi = N3.frac (1858976952696070924915437596056137127088302450807481096589134953910300637514605624225482459561494692258679690338039619338333658090777703246979801345530707880647824655696021) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a6b17ab73752f33
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1135584229063 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (371795390538886660321653926667640592354262872518319241896077781063678852942724843119179415902294205279225277452820932951047545111715137099777827655611902641171927965437103 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 277161004735423353058392852617909050634633833699399518304815203381086507712243936743991337294971354393165471361034089025311466605440683708626088775642553553964986875772928 rfl
  have hInt13 : (371795390538886660321653926667640592354262872518319241896077781063678852942724843119179415902294205279225277452820932951047545111715137099777827655611902641171927965437103 : Int) * 1099511627776 < ((1135584229063 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 82824053693975354301822308255135880546026910841640162950738653249505159424105099693305785041015834959524203166617139975201695799611580769125824127832646446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G029082P01AtanPositive.lo) = N3.frac (1135584229063) 1099511627776 := root129_rdn_cert (1135584229063 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1135584229065 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1858976952696070924915437596056137127088302450807481096589134953910300637514605624225482459561494692258679690338039619338333658090777703246979801345530707880647824655696021 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1386465599678286365124363714409776497119741370967165398741275431147435295508309152306588234653626171590065375371354532170105592876748961496789452228576816577758799956279295 rfl
  have hInt17 : (1858976952696070924915437596056137127088302450807481096589134953910300637514605624225482459561494692258679690338039619338333658090777703246979801345530707880647824655696021 : Int) * 1099511627776 ≤ (1135584229065 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 413459692468707171676712089955448158783562351738033007536493852005523040173436029879897377026309775173382997266901612832460219148512360891970112288799183422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G029082P01AtanPositive.hi) = N3.frac (1135584229065) 1099511627776 := root129_rup_cert (1135584229065 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082P01AtanValue.lo = N3.frac (1135584229063) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G029082P01AtanValue.hi = N3.frac (1135584229065) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1135584229063 : Int) * 1099511627776 = (1135584229063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082P01AtanPositive.lo) = q11EdgeS004G029082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1135584229065 : Int) * 1099511627776 = (1135584229065 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082P01AtanPositive.hi) = q11EdgeS004G029082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082P01 : EV := ⟨⟨((40287597047 : Rat) / 137438953472), ((322300776383 : Rat) / 1099511627776)⟩, ⟨((1265921579995 : Rat) / 2199023255552), ((1265921580001 : Rat) / 2199023255552)⟩, ⟨((1135584229063 : Rat) / 1099511627776), ((1135584229065 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G029082P01AtU_exact : edge q11EdgeS004G029082P01U q11EdgeS004G029082Y = q11EdgeS004G029082P01 := by
  refine q11Edge082_exact q11EdgeS004G029082P01U q11EdgeS004G029082Y q11EdgeS004G029082P01LogArgument q11EdgeS004G029082P01AtanArgument q11EdgeS004G029082P01LogValue q11EdgeS004G029082P01AtanValue q11EdgeS004G029082P01
    q11EdgeS004G029082P01LogArgument_exact q11EdgeS004G029082P01AtanArgument_exact q11EdgeS004G029082P01LogValue_exact q11EdgeS004G029082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P01U = N3.frac (297242732374326770023) (194642074687115822500) := rfl
  have hBridge5 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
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
  have hInt17 : 0 < (194642074687115822500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194642074687115822499 rfl
  have hInt18 : (0 : Int) * 194642074687115822500 ≤ (297242732374326770023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 297242732374326770023 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082P01LogValue.lo = N3.frac (1265921579995) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G029082P01LogValue.hi = N3.frac (1265921580001) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1265921579995 : Int) * (2199023255552 : Int) = (1265921579995 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.lo) = N3.frac (1265921579995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1265921580001 : Int) * (2199023255552 : Int) = (1265921580001 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.hi) = N3.frac (1265921580001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082P01AtanValue.lo = N3.frac (1135584229063) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G029082P01AtanValue.hi = N3.frac (1135584229065) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1265921579995 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933101675557 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.lo) - (1 : Rat)) = N3.frac (-933101675557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (297242732374326770023 : Int) * (-933101675557 : Int) * (428022448745856967783240171520000 : Int) = (-277357691625625238038301099427811 : Int) * 194642074687115822500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.lo) - (1 : Rat))) = N3.frac (-277357691625625238038301099427811) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (1135584229063 : Int) * (2675140304661606048645251072 : Int) = (2517651720000250704537421875 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082P01AtanValue.lo) = N3.frac (2517651720000250704537421875) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-277357691625625238038301099427811 : Int) * 2675140304661606048645251072 + (2517651720000250704537421875 : Int) * 428022448745856967783240171520000) * (428022448745856967783240171520000 : Int) = (125466583574414874687686400572189 : Int) * 428022448745856967783240171520000 * 2675140304661606048645251072 := rfl
  have hBridge57 : ((q11EdgeS004G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P01AtanValue.lo)) = N3.frac (125466583574414874687686400572189) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1265921580001 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-933101675551 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.hi) - (1 : Rat)) = N3.frac (-933101675551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (194642074687115822500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (297242732374326770023 : Int) * (-933101675551 : Int) * (428022448745856967783240171520000 : Int) = (-277357691623841781644055138807673 : Int) * 194642074687115822500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.hi) - (1 : Rat))) = N3.frac (-277357691623841781644055138807673) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (1135584229065 : Int) * (2675140304661606048645251072 : Int) = (2517651720004684812823828125 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082P01AtanValue.hi) = N3.frac (2517651720004684812823828125) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-277357691623841781644055138807673 : Int) * 2675140304661606048645251072 + (2517651720004684812823828125 : Int) * 428022448745856967783240171520000) * (428022448745856967783240171520000 : Int) = (125466583576907788407757361192327 : Int) * 428022448745856967783240171520000 * 2675140304661606048645251072 := rfl
  have hBridge77 : ((q11EdgeS004G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P01AtanValue.hi)) = N3.frac (125466583576907788407757361192327) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (428022448745856967783240171520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (322300776376 : Int) * 428022448745856967783240171520000 ≤ (125466583574414874687686400572189 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252075064617606954778501174001664 rfl
  have hInt80 : (125466583574414874687686400572189 : Int) * 1099511627776 < ((322300776376 : Int)+1) * 428022448745856967783240171520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175947384128250013004738997518335 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P01AtanValue.lo))) = N3.frac (322300776376) 1099511627776 := root129_rdn_cert (322300776376 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (428022448745856967783240171520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((322300776383 : Int)-1) * 428022448745856967783240171520000 < (125466583576907788407757361192327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 424927994402810661754986930634751 rfl
  have hInt84 : (125466583576907788407757361192327 : Int) * 1099511627776 ≤ (322300776383 : Int) * 428022448745856967783240171520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3094454343046306028253240885248 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P01AtanValue.hi))) = N3.frac (322300776383) 1099511627776 := root129_rup_cert (322300776383 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082P01.g.lo = N3.frac (40287597047) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (322300776376 : Int) * 137438953472 = (40287597047 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P01AtanValue.lo))) = q11EdgeS004G029082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082P01.g.hi = N3.frac (322300776383) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (322300776383 : Int) * 1099511627776 = (322300776383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P01AtanValue.hi))) = q11EdgeS004G029082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082P01.l.lo = N3.frac (1265921579995) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1265921579995 : Int) * 2199023255552 = (1265921579995 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.lo) = q11EdgeS004G029082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082P01.l.hi = N3.frac (1265921580001) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1265921580001 : Int) * 2199023255552 = (1265921580001 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P01LogValue.hi) = q11EdgeS004G029082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082P01.a.lo = N3.frac (1135584229063) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1135584229063 : Int) * 1099511627776 = (1135584229063 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G029082P01AtanValue.lo = q11EdgeS004G029082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082P01.a.hi = N3.frac (1135584229065) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1135584229065 : Int) * 1099511627776 = (1135584229065 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G029082P01AtanValue.hi = q11EdgeS004G029082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082P01_exact : edge (q11EdgeS004G029082X - pinnedEdge 1) q11EdgeS004G029082Y = q11EdgeS004G029082P01 := by
  rw [q11EdgeS004G029082P01U_exact]
  exact q11EdgeS004G029082P01AtU_exact

end Li2Lean.P0.Q11Data
end
