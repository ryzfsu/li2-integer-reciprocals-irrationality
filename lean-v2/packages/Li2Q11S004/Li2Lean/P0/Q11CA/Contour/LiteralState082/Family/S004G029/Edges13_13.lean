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
def q11EdgeS004G029082F04U : Rat := ((2492245692948032809421 : Rat) / 389284149374231645000)
def q11EdgeS004G029082F04LogArgument : Rat := ((6337121018309710288189710986402674106355241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082F04AtanArgument : Rat := ((2492245692948032809421 : Rat) / 354728662912500000000)
theorem q11EdgeS004G029082F04U_exact : q11EdgeS004G029082X + frequencyEdge 4 = q11EdgeS004G029082F04U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 2 + (9 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (2492245692948032809421 : Int) * 389284149374231645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G029082X + frequencyEdge 4) = N3.frac (2492245692948032809421) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082F04U = N3.frac (2492245692948032809421) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2492245692948032809421 : Int) * 389284149374231645000 = (2492245692948032809421 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X + frequencyEdge 4) = q11EdgeS004G029082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082F04LogArgument_exact : q11EdgeS004G029082F04U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082F04LogArgument := by
  have hBridge1 : q11EdgeS004G029082F04U = N3.frac (2492245692948032809421) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2492245692948032809421 : Int) * (2492245692948032809421 : Int) * (151542148954019096045439534119406025000000 : Int) = (6211288594018020235207054736402674106355241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082F04U * q11EdgeS004G029082F04U) = N3.frac (6211288594018020235207054736402674106355241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04U ^ 2) = (q11EdgeS004G029082F04U * q11EdgeS004G029082F04U) := pow_two q11EdgeS004G029082F04U
  have hBridge8 : (q11EdgeS004G029082F04U ^ 2) = N3.frac (6211288594018020235207054736402674106355241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt10 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70945732582500000 : Int) * (70945732582500000 : Int) * (6061685958160763841817581364776241 : Int) = (5033296971667602119306250000000000 : Int) * 77856829874846329 * 77856829874846329 := rfl
  have hBridge14 : (q11EdgeS004G029082Y * q11EdgeS004G029082Y) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G029082Y ^ 2) = (q11EdgeS004G029082Y * q11EdgeS004G029082Y) := pow_two q11EdgeS004G029082Y
  have hBridge16 : (q11EdgeS004G029082Y ^ 2) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := hBridge15.trans hBridge14
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6211288594018020235207054736402674106355241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (6337121018309710288189710986402674106355241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082F04U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (6337121018309710288189710986402674106355241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082F04LogArgument = N3.frac (6337121018309710288189710986402674106355241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6337121018309710288189710986402674106355241 : Int) * 151542148954019096045439534119406025000000 = (6337121018309710288189710986402674106355241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082F04U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082F04AtanArgument_exact : q11EdgeS004G029082F04U / q11EdgeS004G029082Y = q11EdgeS004G029082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G029082F04U = N3.frac (2492245692948032809421) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2492245692948032809421 : Int) * 77856829874846329 * (354728662912500000000 : Int) = (2492245692948032809421 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082F04U / q11EdgeS004G029082Y) = N3.frac (2492245692948032809421) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082F04AtanArgument = N3.frac (2492245692948032809421) (354728662912500000000) := rfl
  have hInt10 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2492245692948032809421 : Int) * 354728662912500000000 = (2492245692948032809421 : Int) * 354728662912500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082F04U / q11EdgeS004G029082Y) = q11EdgeS004G029082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082F04LogK : Int := 5
def q11EdgeS004G029082F04LogDown : Rat := ((1436839992691 : Rat) / 1099511627776)
def q11EdgeS004G029082F04LogUp : Rat := ((359209998173 : Rat) / 274877906944)
def q11EdgeS004G029082F04LogY : Rat := ((337328364915 : Rat) / 2536351620467)
theorem q11EdgeS004G029082F04LogK_exact : logRed q11EdgeS004G029082F04LogArgument = q11EdgeS004G029082F04LogK := by
  have hBridge1 : q11EdgeS004G029082F04LogArgument = N3.frac (6337121018309710288189710986402674106355241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-40786253558822730453083067041172192361639 : Int) * 6337121018309710288189710986402674106355241 + (1705581097204507159599124345553538270088499 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082F04LogArgument.num = (6337121018309710288189710986402674106355241 : Int) ∧ q11EdgeS004G029082F04LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (-40786253558822730453083067041172192361639) (1705581097204507159599124345553538270088499) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 6337121018309710288189710986402674106355241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6337121018309710288189710986402674106355241 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6337121018309710288189710986402674106355241 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9698697533057222146908130183641985600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6337121018309710288189710986402674106355241 : Int) * 1 * (9698697533057222146908130183641985600000000 : Int) = (6337121018309710288189710986402674106355241 : Int) * 151542148954019096045439534119406025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082F04LogArgument / pow2z (6 : Int)) = N3.frac (6337121018309710288189710986402674106355241) (9698697533057222146908130183641985600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (9698697533057222146908130183641985600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9698697533057222146908130183641985599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6337121018309710288189710986402674106355241 : Int) * 3 ≤ (4 : Int) * 9698697533057222146908130183641985600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19783427077299757723063387775359920080934277 rfl
  have hBridge42 : (q11EdgeS004G029082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (9698697533057222146908130183641985600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9698697533057222146908130183641985599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (6337121018309710288189710986402674106355241 : Int) * 3 < (2 : Int) * 9698697533057222146908130183641985600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386032011185313429247127408075948880934276 rfl
  have hBridge46 : (q11EdgeS004G029082F04LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 136 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G029082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6337121018309710288189710986402674106355241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G029082F04LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS004G029082F04LogDown_exact : rdn (q11EdgeS004G029082F04LogArgument / pow2z q11EdgeS004G029082F04LogK) = q11EdgeS004G029082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G029082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F04LogArgument = N3.frac (6337121018309710288189710986402674106355241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4849348766528611073454065091820992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6337121018309710288189710986402674106355241 : Int) * 1 * (4849348766528611073454065091820992800000000 : Int) = (6337121018309710288189710986402674106355241 : Int) * 151542148954019096045439534119406025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F04LogArgument / pow2z q11EdgeS004G029082F04LogK) = N3.frac (6337121018309710288189710986402674106355241) (4849348766528611073454065091820992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4849348766528611073454065091820992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1436839992691 : Int) * 4849348766528611073454065091820992800000000 ≤ (6337121018309710288189710986402674106355241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132858850322644298281270645533553618774016 rfl
  have hInt18 : (6337121018309710288189710986402674106355241 : Int) * 1099511627776 < ((1436839992691 : Int)+1) * 4849348766528611073454065091820992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4716489916205966775172794446287439181225983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082F04LogArgument / pow2z q11EdgeS004G029082F04LogK)) = N3.frac (1436839992691) 1099511627776 := root129_rdn_cert (1436839992691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082F04LogDown = N3.frac (1436839992691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1436839992691 : Int) * 1099511627776 = (1436839992691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082F04LogArgument / pow2z q11EdgeS004G029082F04LogK)) = q11EdgeS004G029082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082F04LogUp_exact : rup (q11EdgeS004G029082F04LogArgument / pow2z q11EdgeS004G029082F04LogK) = q11EdgeS004G029082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G029082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G029082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F04LogArgument = N3.frac (6337121018309710288189710986402674106355241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4849348766528611073454065091820992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6337121018309710288189710986402674106355241 : Int) * 1 * (4849348766528611073454065091820992800000000 : Int) = (6337121018309710288189710986402674106355241 : Int) * 151542148954019096045439534119406025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F04LogArgument / pow2z q11EdgeS004G029082F04LogK) = N3.frac (6337121018309710288189710986402674106355241) (4849348766528611073454065091820992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4849348766528611073454065091820992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1436839992692 : Int)-1) * 4849348766528611073454065091820992800000000 < (6337121018309710288189710986402674106355241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132858850322644298281270645533553618774015 rfl
  have hInt18 : (6337121018309710288189710986402674106355241 : Int) * 1099511627776 ≤ (1436839992692 : Int) * 4849348766528611073454065091820992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4716489916205966775172794446287439181225984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082F04LogArgument / pow2z q11EdgeS004G029082F04LogK)) = N3.frac (1436839992692) 1099511627776 := root129_rup_cert (1436839992692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082F04LogUp = N3.frac (359209998173) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1436839992692 : Int) * 274877906944 = (359209998173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082F04LogArgument / pow2z q11EdgeS004G029082F04LogK)) = q11EdgeS004G029082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082F04LogY_exact : logCoordinate q11EdgeS004G029082F04LogDown = q11EdgeS004G029082F04LogY := by
  have hBridge1 : q11EdgeS004G029082F04LogDown = N3.frac (1436839992691) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1436839992691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (337328364915 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082F04LogDown - (1 : Rat)) = N3.frac (337328364915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1436839992691 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2536351620467 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082F04LogDown + (1 : Rat)) = N3.frac (2536351620467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (337328364915 : Int) * 1099511627776 * (2536351620467 : Int) = (337328364915 : Int) * 1099511627776 * (2536351620467 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082F04LogDown - (1 : Rat)) / (q11EdgeS004G029082F04LogDown + (1 : Rat))) = N3.frac (337328364915) (2536351620467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082F04LogDown = ((q11EdgeS004G029082F04LogDown - (1 : Rat)) / (q11EdgeS004G029082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082F04LogDown = N3.frac (337328364915) (2536351620467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt23 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (337328364915 : Int) * 2536351620467 = (337328364915 : Int) * 2536351620467 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082F04LogDown = q11EdgeS004G029082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082F04LogH0 : Rat := ((121917986711352576044342118101710071049861437889101707371969423733296753171189846346916893009350270989705359320122512524569764 : Rat) / 121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939)
def q11EdgeS004G029082F04LogH1 : Rat := ((19041961076968310927533235589130618291034066326388984967770434447660693787203320720869286394432121291 : Rat) / 56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953)
def q11EdgeS004G029082F04LogH2 : Rat := ((2966045419582120179606984935351428109612419108409380228663639626005929210784 : Rat) / 14642642306363537382025169138834785191931622645578031109111742793818799343295)
def q11EdgeS004G029082F04LogH3 : Rat := ((65940448071072393695215925242420921710813889380833 : Rat) / 455229636422055261197769241299644508285405281571131)
def q11EdgeS004G029082F04LogH4 : Rat := ((71787988801087391572894004 : Rat) / 636874874721912104516510811)
def q11EdgeS004G029082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082F04LogP1 : Rat := ((113790425776227402957225 : Rat) / 6433079542645576813298089)
def q11EdgeS004G029082F04LogP2 : Rat := ((12948260998335117760826760242968154675179700625 : Rat) / 41384512402005023745251749209058591662309571051921)
def q11EdgeS004G029082F04LogP3 : Rat := ((1473388132062272349979519318402396156037890131315600383230415180765625 : Rat) / 266229860115700679673184893433359730762393139010509656529304414433069078969)
def q11EdgeS004G029082F04LogP4 : Rat := ((167657462881006340468612767691064663555365972479519707393868524839497414125420636064625390625 : Rat) / 1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241)
def q11EdgeS004G029082F04LogP5 : Rat := ((19077814085791752908139047709742562232379623997648035848990215520460475215563960923345325390847205050039945791015625 : Rat) / 11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449)
def q11EdgeS004G029082F04LogP6 : Rat := ((2170872587701952106827026259169611132992345290454248945992607003527974102897761299986238738563870144537381350744132121996005644961181640625 : Rat) / 70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961)
theorem q11EdgeS004G029082F04LogH6_exact : hsum (q11EdgeS004G029082F04LogY ^ 2) 6 0 = q11EdgeS004G029082F04LogH6 := by
  have hBridge1 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt2 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge6 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge8 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082F04LogH5_exact : hsum (q11EdgeS004G029082F04LogY ^ 2) 5 1 = q11EdgeS004G029082F04LogH5 := by
  have hBridge1 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt2 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge6 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge8 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113790425776227402957225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6433079542645576813298089 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH6)) = q11EdgeS004G029082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 5 0 q11EdgeS004G029082F04LogH6 q11EdgeS004G029082F04LogH5 q11EdgeS004G029082F04LogH6_exact hBridge32
theorem q11EdgeS004G029082F04LogH4_exact : hsum (q11EdgeS004G029082F04LogY ^ 2) 4 2 = q11EdgeS004G029082F04LogH4 := by
  have hBridge1 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt2 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge6 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge8 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F04LogH4 = N3.frac (71787988801087391572894004) (636874874721912104516510811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70763874969101344946278979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113790425776227402957225 : Int) * (1 : Int) * (70763874969101344946278979 : Int) = (113790425776227402957225 : Int) * 6433079542645576813298089 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH5) = N3.frac (113790425776227402957225) (70763874969101344946278979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70763874969101344946278979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (636874874721912104516510811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70763874969101344946278979 + (113790425776227402957225 : Int) * 9) * (636874874721912104516510811 : Int) = (71787988801087391572894004 : Int) * 9 * 70763874969101344946278979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH5)) = N3.frac (71787988801087391572894004) (636874874721912104516510811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (636874874721912104516510811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (636874874721912104516510811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71787988801087391572894004 : Int) * 636874874721912104516510811 = (71787988801087391572894004 : Int) * 636874874721912104516510811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH5)) = q11EdgeS004G029082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 4 1 q11EdgeS004G029082F04LogH5 q11EdgeS004G029082F04LogH4 q11EdgeS004G029082F04LogH5_exact hBridge32
theorem q11EdgeS004G029082F04LogH3_exact : hsum (q11EdgeS004G029082F04LogY ^ 2) 3 3 = q11EdgeS004G029082F04LogH3 := by
  have hBridge1 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt2 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge6 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge8 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F04LogH3 = N3.frac (65940448071072393695215925242420921710813889380833) (455229636422055261197769241299644508285405281571131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F04LogH4 = N3.frac (71787988801087391572894004) (636874874721912104516510811) := rfl
  have hInt19 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (636874874721912104516510811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (455229636422055261197769241299644508285405281571131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113790425776227402957225 : Int) * (71787988801087391572894004 : Int) * (455229636422055261197769241299644508285405281571131 : Int) = (907642867921642095534605056757420527184563442100 : Int) * 6433079542645576813298089 * 636874874721912104516510811 := rfl
  have hBridge23 : ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH4) = N3.frac (907642867921642095534605056757420527184563442100) (455229636422055261197769241299644508285405281571131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (455229636422055261197769241299644508285405281571131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455229636422055261197769241299644508285405281571131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 455229636422055261197769241299644508285405281571131 + (907642867921642095534605056757420527184563442100 : Int) * 7) * (455229636422055261197769241299644508285405281571131 : Int) = (65940448071072393695215925242420921710813889380833 : Int) * 7 * 455229636422055261197769241299644508285405281571131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH4)) = N3.frac (65940448071072393695215925242420921710813889380833) (455229636422055261197769241299644508285405281571131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455229636422055261197769241299644508285405281571131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455229636422055261197769241299644508285405281571131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65940448071072393695215925242420921710813889380833 : Int) * 455229636422055261197769241299644508285405281571131 = (65940448071072393695215925242420921710813889380833 : Int) * 455229636422055261197769241299644508285405281571131 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH4)) = q11EdgeS004G029082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 3 2 q11EdgeS004G029082F04LogH4 q11EdgeS004G029082F04LogH3 q11EdgeS004G029082F04LogH4_exact hBridge32
theorem q11EdgeS004G029082F04LogH2_exact : hsum (q11EdgeS004G029082F04LogY ^ 2) 2 4 = q11EdgeS004G029082F04LogH2 := by
  have hBridge1 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt2 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge6 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge8 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F04LogH2 = N3.frac (2966045419582120179606984935351428109612419108409380228663639626005929210784) (14642642306363537382025169138834785191931622645578031109111742793818799343295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F04LogH3 = N3.frac (65940448071072393695215925242420921710813889380833) (455229636422055261197769241299644508285405281571131) := rfl
  have hInt19 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455229636422055261197769241299644508285405281571131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2928528461272707476405033827766957038386324529115606221822348558763759868659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113790425776227402957225 : Int) * (65940448071072393695215925242420921710813889380833 : Int) * (2928528461272707476405033827766957038386324529115606221822348558763759868659 : Int) = (7503391661882540640390221516894214245218915858754801368258213448433868425 : Int) * 6433079542645576813298089 * 455229636422055261197769241299644508285405281571131 := rfl
  have hBridge23 : ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH3) = N3.frac (7503391661882540640390221516894214245218915858754801368258213448433868425) (2928528461272707476405033827766957038386324529115606221822348558763759868659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2928528461272707476405033827766957038386324529115606221822348558763759868659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14642642306363537382025169138834785191931622645578031109111742793818799343295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2928528461272707476405033827766957038386324529115606221822348558763759868659 + (7503391661882540640390221516894214245218915858754801368258213448433868425 : Int) * 5) * (14642642306363537382025169138834785191931622645578031109111742793818799343295 : Int) = (2966045419582120179606984935351428109612419108409380228663639626005929210784 : Int) * 5 * 2928528461272707476405033827766957038386324529115606221822348558763759868659 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH3)) = N3.frac (2966045419582120179606984935351428109612419108409380228663639626005929210784) (14642642306363537382025169138834785191931622645578031109111742793818799343295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14642642306363537382025169138834785191931622645578031109111742793818799343295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14642642306363537382025169138834785191931622645578031109111742793818799343295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2966045419582120179606984935351428109612419108409380228663639626005929210784 : Int) * 14642642306363537382025169138834785191931622645578031109111742793818799343295 = (2966045419582120179606984935351428109612419108409380228663639626005929210784 : Int) * 14642642306363537382025169138834785191931622645578031109111742793818799343295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH3)) = q11EdgeS004G029082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 2 3 q11EdgeS004G029082F04LogH3 q11EdgeS004G029082F04LogH2 q11EdgeS004G029082F04LogH3_exact hBridge32
theorem q11EdgeS004G029082F04LogH1_exact : hsum (q11EdgeS004G029082F04LogY ^ 2) 1 5 = q11EdgeS004G029082F04LogH1 := by
  have hBridge1 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt2 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge6 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge8 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F04LogH1 = N3.frac (19041961076968310927533235589130618291034066326388984967770434447660693787203320720869286394432121291) (56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F04LogH2 = N3.frac (2966045419582120179606984935351428109612419108409380228663639626005929210784) (14642642306363537382025169138834785191931622645578031109111742793818799343295) := rfl
  have hInt19 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14642642306363537382025169138834785191931622645578031109111742793818799343295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18839456534268783821092861360216717401857056181060976247438984337582913199869473249617506219255692651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113790425776227402957225 : Int) * (2966045419582120179606984935351428109612419108409380228663639626005929210784 : Int) * (18839456534268783821092861360216717401857056181060976247438984337582913199869473249617506219255692651 : Int) = (67501514233175702146791409637966963059003381776002906777150036692593529111282490417260058392142880 : Int) * 6433079542645576813298089 * 14642642306363537382025169138834785191931622645578031109111742793818799343295 := rfl
  have hBridge23 : ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH2) = N3.frac (67501514233175702146791409637966963059003381776002906777150036692593529111282490417260058392142880) (18839456534268783821092861360216717401857056181060976247438984337582913199869473249617506219255692651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18839456534268783821092861360216717401857056181060976247438984337582913199869473249617506219255692651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18839456534268783821092861360216717401857056181060976247438984337582913199869473249617506219255692651 + (67501514233175702146791409637966963059003381776002906777150036692593529111282490417260058392142880 : Int) * 3) * (56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953 : Int) = (19041961076968310927533235589130618291034066326388984967770434447660693787203320720869286394432121291 : Int) * 3 * 18839456534268783821092861360216717401857056181060976247438984337582913199869473249617506219255692651 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH2)) = N3.frac (19041961076968310927533235589130618291034066326388984967770434447660693787203320720869286394432121291) (56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19041961076968310927533235589130618291034066326388984967770434447660693787203320720869286394432121291 : Int) * 56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953 = (19041961076968310927533235589130618291034066326388984967770434447660693787203320720869286394432121291 : Int) * 56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH2)) = q11EdgeS004G029082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 1 4 q11EdgeS004G029082F04LogH2 q11EdgeS004G029082F04LogH1 q11EdgeS004G029082F04LogH2_exact hBridge32
theorem q11EdgeS004G029082F04LogH0_exact : hsum (q11EdgeS004G029082F04LogY ^ 2) 0 6 = q11EdgeS004G029082F04LogH0 := by
  have hBridge1 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt2 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge6 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge8 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F04LogH0 = N3.frac (121917986711352576044342118101710071049861437889101707371969423733296753171189846346916893009350270989705359320122512524569764) (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F04LogH1 = N3.frac (19041961076968310927533235589130618291034066326388984967770434447660693787203320720869286394432121291) (56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953) := rfl
  have hInt19 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (113790425776227402957225 : Int) * (19041961076968310927533235589130618291034066326388984967770434447660693787203320720869286394432121291 : Int) * (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 : Int) = (722264286187524601987942099606874531154113602755533535488299673487048267111248285453134855885993583977511372990701094925825 : Int) * 6433079542645576813298089 * 56518369602806351463278584080650152205571168543182928742316953012748739599608419748852518657767077953 := rfl
  have hBridge23 : ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH1) = N3.frac (722264286187524601987942099606874531154113602755533535488299673487048267111248285453134855885993583977511372990701094925825) (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 + (722264286187524601987942099606874531154113602755533535488299673487048267111248285453134855885993583977511372990701094925825 : Int) * 1) * (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 : Int) = (121917986711352576044342118101710071049861437889101707371969423733296753171189846346916893009350270989705359320122512524569764 : Int) * 1 * 121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH1)) = N3.frac (121917986711352576044342118101710071049861437889101707371969423733296753171189846346916893009350270989705359320122512524569764) (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121917986711352576044342118101710071049861437889101707371969423733296753171189846346916893009350270989705359320122512524569764 : Int) * 121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 = (121917986711352576044342118101710071049861437889101707371969423733296753171189846346916893009350270989705359320122512524569764 : Int) * 121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082F04LogY ^ 2) * q11EdgeS004G029082F04LogH1)) = q11EdgeS004G029082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 0 5 q11EdgeS004G029082F04LogH1 q11EdgeS004G029082F04LogH0 q11EdgeS004G029082F04LogH1_exact hBridge32
theorem q11EdgeS004G029082F04LogP0_exact : (q11EdgeS004G029082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082F04LogP0 := by
  have hBridge1 : q11EdgeS004G029082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082F04LogP1_exact : (q11EdgeS004G029082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082F04LogP1 := by
  have hBridge1 : q11EdgeS004G029082F04LogP1 = N3.frac (113790425776227402957225) (6433079542645576813298089) := rfl
  have hBridge2 : q11EdgeS004G029082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt4 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge8 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge10 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (113790425776227402957225 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 1 * 6433079542645576813298089 := rfl
  have hBridge15 : (q11EdgeS004G029082F04LogP0 * (q11EdgeS004G029082F04LogY ^ 2)) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (113790425776227402957225 : Int) * 6433079542645576813298089 = (113790425776227402957225 : Int) * 6433079542645576813298089 := rfl
  have hBridge19 : (q11EdgeS004G029082F04LogP0 * (q11EdgeS004G029082F04LogY ^ 2)) = q11EdgeS004G029082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 0 q11EdgeS004G029082F04LogP0 q11EdgeS004G029082F04LogP1 q11EdgeS004G029082F04LogP0_exact hBridge19
theorem q11EdgeS004G029082F04LogP2_exact : (q11EdgeS004G029082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082F04LogP2 := by
  have hBridge1 : q11EdgeS004G029082F04LogP2 = N3.frac (12948260998335117760826760242968154675179700625) (41384512402005023745251749209058591662309571051921) := rfl
  have hBridge2 : q11EdgeS004G029082F04LogP1 = N3.frac (113790425776227402957225) (6433079542645576813298089) := rfl
  have hBridge3 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt4 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge8 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge10 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge9.trans hBridge8
  have hInt11 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41384512402005023745251749209058591662309571051921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (113790425776227402957225 : Int) * (113790425776227402957225 : Int) * (41384512402005023745251749209058591662309571051921 : Int) = (12948260998335117760826760242968154675179700625 : Int) * 6433079542645576813298089 * 6433079542645576813298089 := rfl
  have hBridge15 : (q11EdgeS004G029082F04LogP1 * (q11EdgeS004G029082F04LogY ^ 2)) = N3.frac (12948260998335117760826760242968154675179700625) (41384512402005023745251749209058591662309571051921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41384512402005023745251749209058591662309571051921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41384512402005023745251749209058591662309571051921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12948260998335117760826760242968154675179700625 : Int) * 41384512402005023745251749209058591662309571051921 = (12948260998335117760826760242968154675179700625 : Int) * 41384512402005023745251749209058591662309571051921 := rfl
  have hBridge19 : (q11EdgeS004G029082F04LogP1 * (q11EdgeS004G029082F04LogY ^ 2)) = q11EdgeS004G029082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 1 q11EdgeS004G029082F04LogP1 q11EdgeS004G029082F04LogP2 q11EdgeS004G029082F04LogP1_exact hBridge19
theorem q11EdgeS004G029082F04LogP3_exact : (q11EdgeS004G029082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082F04LogP3 := by
  have hBridge1 : q11EdgeS004G029082F04LogP3 = N3.frac (1473388132062272349979519318402396156037890131315600383230415180765625) (266229860115700679673184893433359730762393139010509656529304414433069078969) := rfl
  have hBridge2 : q11EdgeS004G029082F04LogP2 = N3.frac (12948260998335117760826760242968154675179700625) (41384512402005023745251749209058591662309571051921) := rfl
  have hBridge3 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt4 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge8 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge10 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge9.trans hBridge8
  have hInt11 : (41384512402005023745251749209058591662309571051921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (266229860115700679673184893433359730762393139010509656529304414433069078969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12948260998335117760826760242968154675179700625 : Int) * (113790425776227402957225 : Int) * (266229860115700679673184893433359730762393139010509656529304414433069078969 : Int) = (1473388132062272349979519318402396156037890131315600383230415180765625 : Int) * 41384512402005023745251749209058591662309571051921 * 6433079542645576813298089 := rfl
  have hBridge15 : (q11EdgeS004G029082F04LogP2 * (q11EdgeS004G029082F04LogY ^ 2)) = N3.frac (1473388132062272349979519318402396156037890131315600383230415180765625) (266229860115700679673184893433359730762393139010509656529304414433069078969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (266229860115700679673184893433359730762393139010509656529304414433069078969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (266229860115700679673184893433359730762393139010509656529304414433069078969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1473388132062272349979519318402396156037890131315600383230415180765625 : Int) * 266229860115700679673184893433359730762393139010509656529304414433069078969 = (1473388132062272349979519318402396156037890131315600383230415180765625 : Int) * 266229860115700679673184893433359730762393139010509656529304414433069078969 := rfl
  have hBridge19 : (q11EdgeS004G029082F04LogP2 * (q11EdgeS004G029082F04LogY ^ 2)) = q11EdgeS004G029082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 2 q11EdgeS004G029082F04LogP2 q11EdgeS004G029082F04LogP3 q11EdgeS004G029082F04LogP2_exact hBridge19
theorem q11EdgeS004G029082F04LogP4_exact : (q11EdgeS004G029082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082F04LogP4 := by
  have hBridge1 : q11EdgeS004G029082F04LogP4 = N3.frac (167657462881006340468612767691064663555365972479519707393868524839497414125420636064625390625) (1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241) := rfl
  have hBridge2 : q11EdgeS004G029082F04LogP3 = N3.frac (1473388132062272349979519318402396156037890131315600383230415180765625) (266229860115700679673184893433359730762393139010509656529304414433069078969) := rfl
  have hBridge3 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt4 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge8 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge10 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge9.trans hBridge8
  have hInt11 : (266229860115700679673184893433359730762393139010509656529304414433069078969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1473388132062272349979519318402396156037890131315600383230415180765625 : Int) * (113790425776227402957225 : Int) * (1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241 : Int) = (167657462881006340468612767691064663555365972479519707393868524839497414125420636064625390625 : Int) * 266229860115700679673184893433359730762393139010509656529304414433069078969 * 6433079542645576813298089 := rfl
  have hBridge15 : (q11EdgeS004G029082F04LogP3 * (q11EdgeS004G029082F04LogY ^ 2)) = N3.frac (167657462881006340468612767691064663555365972479519707393868524839497414125420636064625390625) (1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167657462881006340468612767691064663555365972479519707393868524839497414125420636064625390625 : Int) * 1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241 = (167657462881006340468612767691064663555365972479519707393868524839497414125420636064625390625 : Int) * 1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241 := rfl
  have hBridge19 : (q11EdgeS004G029082F04LogP3 * (q11EdgeS004G029082F04LogY ^ 2)) = q11EdgeS004G029082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 3 q11EdgeS004G029082F04LogP3 q11EdgeS004G029082F04LogP4 q11EdgeS004G029082F04LogP3_exact hBridge19
theorem q11EdgeS004G029082F04LogP5_exact : (q11EdgeS004G029082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082F04LogP5 := by
  have hBridge1 : q11EdgeS004G029082F04LogP5 = N3.frac (19077814085791752908139047709742562232379623997648035848990215520460475215563960923345325390847205050039945791015625) (11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449) := rfl
  have hBridge2 : q11EdgeS004G029082F04LogP4 = N3.frac (167657462881006340468612767691064663555365972479519707393868524839497414125420636064625390625) (1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241) := rfl
  have hBridge3 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt4 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge8 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge10 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge9.trans hBridge8
  have hInt11 : (1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167657462881006340468612767691064663555365972479519707393868524839497414125420636064625390625 : Int) * (113790425776227402957225 : Int) * (11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449 : Int) = (19077814085791752908139047709742562232379623997648035848990215520460475215563960923345325390847205050039945791015625 : Int) * 1712677866751707620099351032746974309259732380096452386130816757962083018169952113601591474477790241 * 6433079542645576813298089 := rfl
  have hBridge15 : (q11EdgeS004G029082F04LogP4 * (q11EdgeS004G029082F04LogY ^ 2)) = N3.frac (19077814085791752908139047709742562232379623997648035848990215520460475215563960923345325390847205050039945791015625) (11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19077814085791752908139047709742562232379623997648035848990215520460475215563960923345325390847205050039945791015625 : Int) * 11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449 = (19077814085791752908139047709742562232379623997648035848990215520460475215563960923345325390847205050039945791015625 : Int) * 11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449 := rfl
  have hBridge19 : (q11EdgeS004G029082F04LogP4 * (q11EdgeS004G029082F04LogY ^ 2)) = q11EdgeS004G029082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 4 q11EdgeS004G029082F04LogP4 q11EdgeS004G029082F04LogP5 q11EdgeS004G029082F04LogP4_exact hBridge19
theorem q11EdgeS004G029082F04LogP6_exact : (q11EdgeS004G029082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082F04LogP6 := by
  have hBridge1 : q11EdgeS004G029082F04LogP6 = N3.frac (2170872587701952106827026259169611132992345290454248945992607003527974102897761299986238738563870144537381350744132121996005644961181640625) (70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961) := rfl
  have hBridge2 : q11EdgeS004G029082F04LogP5 = N3.frac (19077814085791752908139047709742562232379623997648035848990215520460475215563960923345325390847205050039945791015625) (11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449) := rfl
  have hBridge3 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hInt4 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge8 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge10 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge9.trans hBridge8
  have hInt11 : (11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19077814085791752908139047709742562232379623997648035848990215520460475215563960923345325390847205050039945791015625 : Int) * (113790425776227402957225 : Int) * (70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961 : Int) = (2170872587701952106827026259169611132992345290454248945992607003527974102897761299986238738563870144537381350744132121996005644961181640625 : Int) * 11017792947742277403850379636554836047155211298758743076043738550891791354916236187405796195769479764157077086102891948149449 * 6433079542645576813298089 := rfl
  have hBridge15 : (q11EdgeS004G029082F04LogP5 * (q11EdgeS004G029082F04LogY ^ 2)) = N3.frac (2170872587701952106827026259169611132992345290454248945992607003527974102897761299986238738563870144537381350744132121996005644961181640625) (70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2170872587701952106827026259169611132992345290454248945992607003527974102897761299986238738563870144537381350744132121996005644961181640625 : Int) * 70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961 = (2170872587701952106827026259169611132992345290454248945992607003527974102897761299986238738563870144537381350744132121996005644961181640625 : Int) * 70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961 := rfl
  have hBridge19 : (q11EdgeS004G029082F04LogP5 * (q11EdgeS004G029082F04LogY ^ 2)) = q11EdgeS004G029082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04LogY ^ 2) 5 q11EdgeS004G029082F04LogP5 q11EdgeS004G029082F04LogP6 q11EdgeS004G029082F04LogP5_exact hBridge19
def q11EdgeS004G029082F04LogPositive : QI := ⟨((1026206101525 : Rat) / 274877906944), ((513103050765 : Rat) / 137438953472)⟩
theorem q11EdgeS004G029082F04LogPositive_exact : logPos q11EdgeS004G029082F04LogArgument q11EdgeS004G029082F04LogK = q11EdgeS004G029082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082F04LogArgument q11EdgeS004G029082F04LogK q11EdgeS004G029082F04LogDown q11EdgeS004G029082F04LogUp q11EdgeS004G029082F04LogY q11EdgeS004G029082F04LogH0 q11EdgeS004G029082F04LogP6 q11EdgeS004G029082F04LogPositive
    q11EdgeS004G029082F04LogDown_exact q11EdgeS004G029082F04LogUp_exact q11EdgeS004G029082F04LogY_exact q11EdgeS004G029082F04LogH0_exact q11EdgeS004G029082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F04LogDown = N3.frac (1436839992691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082F04LogUp = N3.frac (359209998173) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G029082F04LogY = N3.frac (337328364915) (2536351620467) := rfl
  have hBridge7 : q11EdgeS004G029082F04LogH0 = N3.frac (121917986711352576044342118101710071049861437889101707371969423733296753171189846346916893009350270989705359320122512524569764) (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939) := rfl
  have hBridge8 : q11EdgeS004G029082F04LogP6 = N3.frac (2170872587701952106827026259169611132992345290454248945992607003527974102897761299986238738563870144537381350744132121996005644961181640625) (70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1436839992691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1436839992690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2536351620467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2536351620466 rfl
  have hInt15 : (0 : Int) * 2536351620467 ≤ (337328364915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337328364915 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G029082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (337328364915 : Int) * (121917986711352576044342118101710071049861437889101707371969423733296753171189846346916893009350270989705359320122512524569764 : Int) * (307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513 : Int) = (41126395111069262545111125236117681932638236280441508045921247411327788789715811953255561370236120719469467657069483207394727253967430060 : Int) * 2536351620467 * 121195722425165051442354176002103196518707324286346173836481124059809704904078598061463758153464277405727847947131811429643939 := rfl
  have hBridge21 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0) = N3.frac (41126395111069262545111125236117681932638236280441508045921247411327788789715811953255561370236120719469467657069483207394727253967430060) (307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (41126395111069262545111125236117681932638236280441508045921247411327788789715811953255561370236120719469467657069483207394727253967430060 : Int) * (307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513 : Int) = (82252790222138525090222250472235363865276472560883016091842494822655577579431623906511122740472241438938935314138966414789454507934860120 : Int) * 1 * 307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0)) = N3.frac (82252790222138525090222250472235363865276472560883016091842494822655577579431623906511122740472241438938935314138966414789454507934860120) (307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (179772388500538447533794592648274628413446589506954586641204299519296613801537269130949101723344092747257908792525301914275664107550859187320905232661325580902787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337328364915 : Int) * (2170872587701952106827026259169611132992345290454248945992607003527974102897761299986238738563870144537381350744132121996005644961181640625 : Int) * (179772388500538447533794592648274628413446589506954586641204299519296613801537269130949101723344092747257908792525301914275664107550859187320905232661325580902787 : Int) = (732296900448294441549600176737453949148688448040032554566048262178269140592965782738322725680582471151179570142332207243641890375865411478348388671875 : Int) * 2536351620467 * 70878338417225551515980367142593500879761862275273093625185834760692537168128863092504864392242397793441868688138732608736195645961365491057958102961 := rfl
  have hBridge31 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) = N3.frac (732296900448294441549600176737453949148688448040032554566048262178269140592965782738322725680582471151179570142332207243641890375865411478348388671875) (179772388500538447533794592648274628413446589506954586641204299519296613801537269130949101723344092747257908792525301914275664107550859187320905232661325580902787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2536351620467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (337328364915 : Int) * (337328364915 : Int) * (6433079542645576813298089 : Int) = (113790425776227402957225 : Int) * 2536351620467 * 2536351620467 := rfl
  have hBridge36 : (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) = N3.frac (113790425776227402957225) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G029082F04LogY ^ 2) = (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogY) := pow_two q11EdgeS004G029082F04LogY
  have hBridge38 : (q11EdgeS004G029082F04LogY ^ 2) = N3.frac (113790425776227402957225) (6433079542645576813298089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6433079542645576813298089 - (113790425776227402957225 : Int) * 1) * (6433079542645576813298089 : Int) = (6319289116869349410340864 : Int) * 1 * 6433079542645576813298089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2)) = N3.frac (6319289116869349410340864) (6433079542645576813298089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (179772388500538447533794592648274628413446589506954586641204299519296613801537269130949101723344092747257908792525301914275664107550859187320905232661325580902787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6433079542645576813298089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (176592515393937151203041250856080504370670082065462901055534138930710689964730200606324325793013208135231645829695496149208121734776011433464217075276115043418112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6319289116869349410340864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (732296900448294441549600176737453949148688448040032554566048262178269140592965782738322725680582471151179570142332207243641890375865411478348388671875 : Int) * 6433079542645576813298089 * (176592515393937151203041250856080504370670082065462901055534138930710689964730200606324325793013208135231645829695496149208121734776011433464217075276115043418112 : Int) = (732296900448294441549600176737453949148688448040032554566048262178269140592965782738322725680582471151179570142332207243641890375865411478348388671875 : Int) * 179772388500538447533794592648274628413446589506954586641204299519296613801537269130949101723344092747257908792525301914275664107550859187320905232661325580902787 * (6319289116869349410340864 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2))) = N3.frac (732296900448294441549600176737453949148688448040032554566048262178269140592965782738322725680582471151179570142332207243641890375865411478348388671875) (176592515393937151203041250856080504370670082065462901055534138930710689964730200606324325793013208135231645829695496149208121734776011433464217075276115043418112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (176592515393937151203041250856080504370670082065462901055534138930710689964730200606324325793013208135231645829695496149208121734776011433464217075276115043418112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (88296257696968575601520625428040252185335041032731450527767069465355344982365100303162162896506604067615822914847748074604060867388005716732108537638057521709056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (732296900448294441549600176737453949148688448040032554566048262178269140592965782738322725680582471151179570142332207243641890375865411478348388671875 : Int) * (88296257696968575601520625428040252185335041032731450527767069465355344982365100303162162896506604067615822914847748074604060867388005716732108537638057521709056 : Int) = (732296900448294441549600176737453949148688448040032554566048262178269140592965782738322725680582471151179570142332207243641890375865411478348388671875 : Int) * 1 * 176592515393937151203041250856080504370670082065462901055534138930710689964730200606324325793013208135231645829695496149208121734776011433464217075276115043418112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2)))) = N3.frac (732296900448294441549600176737453949148688448040032554566048262178269140592965782738322725680582471151179570142332207243641890375865411478348388671875) (88296257696968575601520625428040252185335041032731450527767069465355344982365100303162162896506604067615822914847748074604060867388005716732108537638057521709056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS004G029082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G029082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G029082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G029082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((359209998173 : Int) * 1099511627776 - (1436839992691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G029082F04LogUp - q11EdgeS004G029082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1436839992691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1436839992691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1436839992691 : Int) = (1 : Int) * 1099511627776 * (1436839992691 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G029082F04LogUp - q11EdgeS004G029082F04LogDown) / q11EdgeS004G029082F04LogDown) = N3.frac (1) (1436839992691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (88296257696968575601520625428040252185335041032731450527767069465355344982365100303162162896506604067615822914847748074604060867388005716732108537638057521709056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((82252790222138525090222250472235363865276472560883016091842494822655577579431623906511122740472241438938935314138966414789454507934860120 : Int) * 88296257696968575601520625428040252185335041032731450527767069465355344982365100303162162896506604067615822914847748074604060867388005716732108537638057521709056 - (732296900448294441549600176737453949148688448040032554566048262178269140592965782738322725680582471151179570142332207243641890375865411478348388671875 : Int) * 307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513) * (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 : Int) = (259889581033393543357789409263932763804590434322985500528905428190048643465303723241346836710532974412187155856033952690277294550917733901867609226311786404581215 : Int) * 307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513 * 88296257696968575601520625428040252185335041032731450527767069465355344982365100303162162896506604067615822914847748074604060867388005716732108537638057521709056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2))))) = N3.frac (259889581033393543357789409263932763804590434322985500528905428190048643465303723241346836710532974412187155856033952690277294550917733901867609226311786404581215) (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G029082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((259889581033393543357789409263932763804590434322985500528905428190048643465303723241346836710532974412187155856033952690277294550917733901867609226311786404581215 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616) * (92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000 : Int) = (345803851628212083515115530549146815437476657027325467506629055355716658006071328734121607806941404258943108992266385357320094067870904768092499303297478719970292100102099000111 : Int) * 971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2))))) + ((q11EdgeS004G029082F04LogK : Rat) * L2.lo)) = N3.frac (345803851628212083515115530549146815437476657027325467506629055355716658006071328734121607806941404258943108992266385357320094067870904768092499303297478719970292100102099000111) (92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (88296257696968575601520625428040252185335041032731450527767069465355344982365100303162162896506604067615822914847748074604060867388005716732108537638057521709056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((82252790222138525090222250472235363865276472560883016091842494822655577579431623906511122740472241438938935314138966414789454507934860120 : Int) * 88296257696968575601520625428040252185335041032731450527767069465355344982365100303162162896506604067615822914847748074604060867388005716732108537638057521709056 + (732296900448294441549600176737453949148688448040032554566048262178269140592965782738322725680582471151179570142332207243641890375865411478348388671875 : Int) * 307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513) * (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 : Int) = (259889581049504075167651886978023967692814421204256646385786144390501705233225644334392083930776074377159970221359903233408603110277855490136648278835450955362465 : Int) * 307394966966736109365750429940278966090383875033775782332684177290156006861112828990727167858530903667815041968296349264422476643474899513 * 88296257696968575601520625428040252185335041032731450527767069465355344982365100303162162896506604067615822914847748074604060867388005716732108537638057521709056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2))))) = N3.frac (259889581049504075167651886978023967692814421204256646385786144390501705233225644334392083930776074377159970221359903233408603110277855490136648278835450955362465) (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1436839992691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((259889581049504075167651886978023967692814421204256646385786144390501705233225644334392083930776074377159970221359903233408603110277855490136648278835450955362465 : Int) * 1436839992691 + (1 : Int) * 971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616) * (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 : Int) = (259889581050180043848651378515733114521149237149203790948144323145325740117504881941921776712692855880244049625319502364560321658208422245214305133980524274708641 : Int) * 971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 * 1436839992691 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2))))) + ((q11EdgeS004G029082F04LogUp - q11EdgeS004G029082F04LogDown) / q11EdgeS004G029082F04LogDown)) = N3.frac (259889581050180043848651378515733114521149237149203790948144323145325740117504881941921776712692855880244049625319502364560321658208422245214305133980524274708641) (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G029082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((259889581050180043848651378515733114521149237149203790948144323145325740117504881941921776712692855880244049625319502364560321658208422245214305133980524274708641 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616) * (92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000 : Int) = (345803851629812968953626259711852582341796652642784957738088894433864291218278011656596419740095506773661242225202616293179955190727742468693115687362637390829408842195194127569 : Int) * 971258834666654331616726879708442774038685451360045955805437764118908794806016103334783791861572644743774052063325228820644669541268062884053193914018632738799616 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2))))) + ((q11EdgeS004G029082F04LogUp - q11EdgeS004G029082F04LogDown) / q11EdgeS004G029082F04LogDown)) + ((q11EdgeS004G029082F04LogK : Rat) * L2.hi)) = N3.frac (345803851629812968953626259711852582341796652642784957738088894433864291218278011656596419740095506773661242225202616293179955190727742468693115687362637390829408842195194127569) (92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (4104824406100 : Int) * 92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000 ≤ (345803851628212083515115530549146815437476657027325467506629055355716658006071328734121607806941404258943108992266385357320094067870904768092499303297478719970292100102099000111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46157819453665447021605744793910105445829107371538228993452263450120994003739246627842583423821125211606811824214645199715218829977357755307155691729331585452407406347614683136 rfl
  have hInt114 : (345803851628212083515115530549146815437476657027325467506629055355716658006071328734121607806941404258943108992266385357320094067870904768092499303297478719970292100102099000111 : Int) * 1099511627776 < ((4104824406100 : Int)+1) * 92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46468641066759808908029005544495768237974970860277677131181312382141883918892599164430345945301632198802548304505183293464547781242817309166301064292037656147592593652385316863 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2))))) + ((q11EdgeS004G029082F04LogK : Rat) * L2.lo))) = N3.frac (4104824406100) 1099511627776 := root129_rdn_cert (4104824406100 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((4104824406120 : Int)-1) * 92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000 < (345803851629812968953626259711852582341796652642784957738088894433864291218278011656596419740095506773661242225202616293179955190727742468693115687362637390829408842195194127569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46447223945412963285836809875505330992598675546614682210533786632295886509515459556393483220598403183585621672061657242920392816022684842729275571351381463445408327707387756543 rfl
  have hInt118 : (345803851629812968953626259711852582341796652642784957738088894433864291218278011656596419740095506773661242225202616293179955190727742468693115687362637390829408842195194127569 : Int) * 1099511627776 ≤ (4104824406120 : Int) * 92626460520425255929634750338405873683804078231815906124633575832262877922631845792272929369122757410409360128719828493179766611220175064473456756021369241600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46179236575012292643797940462900542691205402685201223914099789199966991413116386235879446148524354226823738456658171250259373795197490221744181184669987778154591672292612243456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2))))) + ((q11EdgeS004G029082F04LogUp - q11EdgeS004G029082F04LogDown) / q11EdgeS004G029082F04LogDown)) + ((q11EdgeS004G029082F04LogK : Rat) * L2.hi))) = N3.frac (4104824406120) 1099511627776 := root129_rup_cert (4104824406120 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G029082F04LogPositive.lo = N3.frac (1026206101525) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G029082F04LogPositive.hi = N3.frac (513103050765) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4104824406100 : Int) * 274877906944 = (1026206101525 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2))))) + ((q11EdgeS004G029082F04LogK : Rat) * L2.lo))) = q11EdgeS004G029082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4104824406120 : Int) * 137438953472 = (513103050765 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082F04LogY * q11EdgeS004G029082F04LogP6) / ((1 : Rat) - (q11EdgeS004G029082F04LogY ^ 2))))) + ((q11EdgeS004G029082F04LogUp - q11EdgeS004G029082F04LogDown) / q11EdgeS004G029082F04LogDown)) + ((q11EdgeS004G029082F04LogK : Rat) * L2.hi))) = q11EdgeS004G029082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G029082F04LogValue : QI := ⟨((1026206101525 : Rat) / 274877906944), ((513103050765 : Rat) / 137438953472)⟩
theorem q11EdgeS004G029082F04LogValue_exact : logI q11EdgeS004G029082F04LogArgument = q11EdgeS004G029082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082F04LogArgument q11EdgeS004G029082F04LogK q11EdgeS004G029082F04LogPositive q11EdgeS004G029082F04LogValue q11EdgeS004G029082F04LogK_exact q11EdgeS004G029082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F04LogArgument = N3.frac (6337121018309710288189710986402674106355241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (6337121018309710288189710986402674106355241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6337121018309710288189710986402674106355240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082F04LogPositive.lo = N3.frac (1026206101525) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G029082F04LogPositive.hi = N3.frac (513103050765) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G029082F04LogValue.lo = N3.frac (1026206101525) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G029082F04LogValue.hi = N3.frac (513103050765) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1026206101525 : Int) * 274877906944 = (1026206101525 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G029082F04LogPositive.lo = q11EdgeS004G029082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (513103050765 : Int) * 137438953472 = (513103050765 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G029082F04LogPositive.hi = q11EdgeS004G029082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082F04AtanMagnitude : Rat := ((2492245692948032809421 : Rat) / 354728662912500000000)
def q11EdgeS004G029082F04AtanReduced : Rat := ((354728662912500000000 : Rat) / 2492245692948032809421)
def q11EdgeS004G029082F04AtanRatio : Rat := ((-1073331041298032809421 : Rat) / 10323711434704631237684)
def q11EdgeS004G029082F04AtanDown : Rat := ((-114313536157 : Rat) / 1099511627776)
def q11EdgeS004G029082F04AtanUp : Rat := ((-28578384039 : Rat) / 274877906944)
def q11EdgeS004G029082F04AtanIndex : Nat := 1
theorem q11EdgeS004G029082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082F04AtanArgument = q11EdgeS004G029082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082F04AtanArgument = N3.frac (2492245692948032809421) (354728662912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (0 : Int) * 354728662912500000000 ≤ (2492245692948032809421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2492245692948032809421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082F04AtanMagnitude = N3.frac (2492245692948032809421) (354728662912500000000) := rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2492245692948032809421 : Int) * 354728662912500000000 = (2492245692948032809421 : Int) * 354728662912500000000 := rfl
  have hBridge11 : q11EdgeS004G029082F04AtanArgument = q11EdgeS004G029082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082F04AtanMagnitude = q11EdgeS004G029082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G029082F04AtanMagnitude = N3.frac (2492245692948032809421) (354728662912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (1 : Int) * 354728662912500000000 < (2492245692948032809421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2137517030035532809420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2492245692948032809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2492245692948032809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 354728662912500000000 * (2492245692948032809421 : Int) = (354728662912500000000 : Int) * 1 * (2492245692948032809421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082F04AtanMagnitude) = N3.frac (354728662912500000000) (2492245692948032809421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082F04AtanReduced = N3.frac (354728662912500000000) (2492245692948032809421) := rfl
  have hInt14 : (2492245692948032809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2492245692948032809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (354728662912500000000 : Int) * 2492245692948032809421 = (354728662912500000000 : Int) * 2492245692948032809421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082F04AtanMagnitude) = q11EdgeS004G029082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082F04AtanIndex_exact : atIdx q11EdgeS004G029082F04AtanReduced = q11EdgeS004G029082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G029082F04AtanReduced = N3.frac (354728662912500000000) (2492245692948032809421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2492245692948032809421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2492245692948032809420 rfl
  have hInt12 : (1 : Int) * 2492245692948032809421 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345583610351967190579 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2492245692948032809421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2492245692948032809420 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (354728662912500000000 : Int) * 8 < (3 : Int) * 2492245692948032809421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4638907775544098428262 rfl
  have hBridge25 : q11EdgeS004G029082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G029082F04AtanIndex]
theorem q11EdgeS004G029082F04AtanRatio_exact : (q11EdgeS004G029082F04AtanReduced - (q11EdgeS004G029082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082F04AtanReduced * ((q11EdgeS004G029082F04AtanIndex : Rat) / 4)) = q11EdgeS004G029082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G029082F04AtanReduced = N3.frac (354728662912500000000) (2492245692948032809421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G029082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G029082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G029082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2492245692948032809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9968982771792131237684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((354728662912500000000 : Int) * 4 - (1 : Int) * 2492245692948032809421) * (9968982771792131237684 : Int) = (-1073331041298032809421 : Int) * 2492245692948032809421 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082F04AtanReduced - ((q11EdgeS004G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1073331041298032809421) (9968982771792131237684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2492245692948032809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2492245692948032809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354728662912500000000 : Int) * (1 : Int) * (2492245692948032809421 : Int) = (88682165728125000000 : Int) * 2492245692948032809421 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082F04AtanReduced * ((q11EdgeS004G029082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (88682165728125000000) (2492245692948032809421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2492245692948032809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2492245692948032809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2492245692948032809421 + (88682165728125000000 : Int) * 1) * (2492245692948032809421 : Int) = (2580927858676157809421 : Int) * 1 * 2492245692948032809421 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082F04AtanReduced * ((q11EdgeS004G029082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2580927858676157809421) (2492245692948032809421) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9968982771792131237684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2492245692948032809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10323711434704631237684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2580927858676157809421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1073331041298032809421 : Int) * 2492245692948032809421 * (10323711434704631237684 : Int) = (-1073331041298032809421 : Int) * 9968982771792131237684 * (2580927858676157809421 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082F04AtanReduced - ((q11EdgeS004G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082F04AtanReduced * ((q11EdgeS004G029082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1073331041298032809421) (10323711434704631237684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082F04AtanRatio = N3.frac (-1073331041298032809421) (10323711434704631237684) := rfl
  have hInt35 : (10323711434704631237684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10323711434704631237684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1073331041298032809421 : Int) * 10323711434704631237684 = (-1073331041298032809421 : Int) * 10323711434704631237684 := rfl
  have hBridge38 : ((q11EdgeS004G029082F04AtanReduced - ((q11EdgeS004G029082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082F04AtanReduced * ((q11EdgeS004G029082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082F04AtanDown_exact : rdn q11EdgeS004G029082F04AtanRatio = q11EdgeS004G029082F04AtanDown := by
  have hBridge1 : q11EdgeS004G029082F04AtanRatio = N3.frac (-1073331041298032809421) (10323711434704631237684) := rfl
  have hInt2 : 0 < (10323711434704631237684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-114313536157 : Int) * 10323711434704631237684 ≤ (-1073331041298032809421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5433073371203496862692 rfl
  have hInt4 : (-1073331041298032809421 : Int) * 1099511627776 < ((-114313536157 : Int)+1) * 10323711434704631237684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890638063501134374991 rfl
  have hBridge5 : (rdn q11EdgeS004G029082F04AtanRatio) = N3.frac (-114313536157) 1099511627776 := root129_rdn_cert (-114313536157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114313536157 : Int) * 1099511627776 = (-114313536157 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082F04AtanRatio) = q11EdgeS004G029082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082F04AtanUp_exact : rup q11EdgeS004G029082F04AtanRatio = q11EdgeS004G029082F04AtanUp := by
  have hBridge1 : q11EdgeS004G029082F04AtanRatio = N3.frac (-1073331041298032809421) (10323711434704631237684) := rfl
  have hInt2 : 0 < (10323711434704631237684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-114313536156 : Int)-1) * 10323711434704631237684 < (-1073331041298032809421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5433073371203496862691 rfl
  have hInt4 : (-1073331041298032809421 : Int) * 1099511627776 ≤ (-114313536156 : Int) * 10323711434704631237684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4890638063501134374992 rfl
  have hBridge5 : (rup q11EdgeS004G029082F04AtanRatio) = N3.frac (-114313536156) 1099511627776 := root129_rup_cert (-114313536156 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082F04AtanUp = N3.frac (-28578384039) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-114313536156 : Int) * 274877906944 = (-28578384039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082F04AtanRatio) = q11EdgeS004G029082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082F04AtanH0 : Rat := ((8915464730857087551935537782848950258901114792543695082722639158389271296991889353475926223418436237936837989765561006841933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G029082F04AtanH1 : Rat := ((2451187256117180055326076784442375076089662162559226488448039187384782533103001194139967257274326043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G029082F04AtanH2 : Rat := ((1215050135109253403437336469616164291639924571020827441174967517483076033213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G029082F04AtanH3 : Rat := ((143482994079220936719499130509631251773318801373039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G029082F04AtanH4 : Rat := ((13180575754822461204810095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G029082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082F04AtanP1 : Rat := ((13067584548717746328649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G029082F04AtanP2 : Rat := ((170761765937886785971789964023593118318165201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G029082F04AtanP3 : Rat := ((2231443814081685722713883800580844022734469080989158690503621143449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G029082F04AtanP4 : Rat := ((29159580706225631765071812232404681102810004520753072132209207683660470362602531127370401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G029082F04AtanP5 : Rat := ((381045286283762175051628041455729682563593163065586499980544065681905467745297256813920912485668596315300918249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G029082F04AtanP6 : Rat := ((4979341495403420797290703154737157514718143398159695640963161829694938186577910396953246821205145854549908675114264099748878235615601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G029082F04AtanH6_exact : hsum (-q11EdgeS004G029082F04AtanDown ^ 2) 6 0 = q11EdgeS004G029082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge8 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (-13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082F04AtanH5_exact : hsum (-q11EdgeS004G029082F04AtanDown ^ 2) 5 1 = q11EdgeS004G029082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge8 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (-13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13067584548717746328649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH6)) = q11EdgeS004G029082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F04AtanDown ^ 2) 5 0 q11EdgeS004G029082F04AtanH6 q11EdgeS004G029082F04AtanH5 q11EdgeS004G029082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_944247b9f617139a : q11EdgeS004G029082F04AtanH4 = N3.frac (13180575754822461204810095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanH4_exact : hsum (-q11EdgeS004G029082F04AtanDown ^ 2) 4 2 = q11EdgeS004G029082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge8 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (-13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F04AtanH4 = N3.frac (13180575754822461204810095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_944247b9f617139a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13067584548717746328649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13067584548717746328649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH5) = N3.frac (-13067584548717746328649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13067584548717746328649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13180575754822461204810095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH5)) = N3.frac (13180575754822461204810095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13180575754822461204810095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13180575754822461204810095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH5)) = q11EdgeS004G029082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F04AtanDown ^ 2) 4 1 q11EdgeS004G029082F04AtanH5 q11EdgeS004G029082F04AtanH4 q11EdgeS004G029082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d35a9afb9c631041 : q11EdgeS004G029082F04AtanH3 = N3.frac (143482994079220936719499130509631251773318801373039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanH3_exact : hsum (-q11EdgeS004G029082F04AtanDown ^ 2) 3 3 = q11EdgeS004G029082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge8 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (-13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F04AtanH3 = N3.frac (143482994079220936719499130509631251773318801373039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d35a9afb9c631041
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F04AtanH4 = N3.frac (13180575754822461204810095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_944247b9f617139a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13067584548717746328649 : Int) * (13180575754822461204810095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-172238288076921740380809704182966738945502911655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH4) = N3.frac (-172238288076921740380809704182966738945502911655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-172238288076921740380809704182966738945502911655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143482994079220936719499130509631251773318801373039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH4)) = N3.frac (143482994079220936719499130509631251773318801373039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143482994079220936719499130509631251773318801373039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143482994079220936719499130509631251773318801373039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH4)) = q11EdgeS004G029082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F04AtanDown ^ 2) 3 2 q11EdgeS004G029082F04AtanH4 q11EdgeS004G029082F04AtanH3 q11EdgeS004G029082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f2829a8c4e66fb84 : q11EdgeS004G029082F04AtanH2 = N3.frac (1215050135109253403437336469616164291639924571020827441174967517483076033213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanH2_exact : hsum (-q11EdgeS004G029082F04AtanDown ^ 2) 2 4 = q11EdgeS004G029082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge8 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (-13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F04AtanH2 = N3.frac (1215050135109253403437336469616164291639924571020827441174967517483076033213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2829a8c4e66fb84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F04AtanH3 = N3.frac (143482994079220936719499130509631251773318801373039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d35a9afb9c631041
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13067584548717746328649 : Int) * (143482994079220936719499130509631251773318801373039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1874976156433387392777739679735647965704353902795299360661116002541894311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH3) = N3.frac (-1874976156433387392777739679735647965704353902795299360661116002541894311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1874976156433387392777739679735647965704353902795299360661116002541894311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215050135109253403437336469616164291639924571020827441174967517483076033213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH3)) = N3.frac (1215050135109253403437336469616164291639924571020827441174967517483076033213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215050135109253403437336469616164291639924571020827441174967517483076033213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215050135109253403437336469616164291639924571020827441174967517483076033213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH3)) = q11EdgeS004G029082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F04AtanDown ^ 2) 2 3 q11EdgeS004G029082F04AtanH3 q11EdgeS004G029082F04AtanH2 q11EdgeS004G029082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cca06cf813c9d6ba : q11EdgeS004G029082F04AtanH1 = N3.frac (2451187256117180055326076784442375076089662162559226488448039187384782533103001194139967257274326043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanH1_exact : hsum (-q11EdgeS004G029082F04AtanDown ^ 2) 1 5 = q11EdgeS004G029082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge8 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (-13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F04AtanH1 = N3.frac (2451187256117180055326076784442375076089662162559226488448039187384782533103001194139967257274326043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cca06cf813c9d6ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F04AtanH2 = N3.frac (1215050135109253403437336469616164291639924571020827441174967517483076033213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2829a8c4e66fb84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13067584548717746328649 : Int) * (1215050135109253403437336469616164291639924571020827441174967517483076033213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15877770371471089840173286183457616276461560762707460840793869649881250173638641136553953137419237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH2) = N3.frac (-15877770371471089840173286183457616276461560762707460840793869649881250173638641136553953137419237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15877770371471089840173286183457616276461560762707460840793869649881250173638641136553953137419237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451187256117180055326076784442375076089662162559226488448039187384782533103001194139967257274326043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH2)) = N3.frac (2451187256117180055326076784442375076089662162559226488448039187384782533103001194139967257274326043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451187256117180055326076784442375076089662162559226488448039187384782533103001194139967257274326043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451187256117180055326076784442375076089662162559226488448039187384782533103001194139967257274326043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH2)) = q11EdgeS004G029082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F04AtanDown ^ 2) 1 4 q11EdgeS004G029082F04AtanH2 q11EdgeS004G029082F04AtanH1 q11EdgeS004G029082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_657b94aa01ac94c2 : q11EdgeS004G029082F04AtanH0 = N3.frac (8915464730857087551935537782848950258901114792543695082722639158389271296991889353475926223418436237936837989765561006841933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanH0_exact : hsum (-q11EdgeS004G029082F04AtanDown ^ 2) 0 6 = q11EdgeS004G029082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge8 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (-13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F04AtanH0 = N3.frac (8915464730857087551935537782848950258901114792543695082722639158389271296991889353475926223418436237936837989765561006841933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_657b94aa01ac94c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F04AtanH1 = N3.frac (2451187256117180055326076784442375076089662162559226488448039187384782533103001194139967257274326043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cca06cf813c9d6ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13067584548717746328649 : Int) * (2451187256117180055326076784442375076089662162559226488448039187384782533103001194139967257274326043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32031096714050711222222148141485885651315779609564389235595512024072713296465385915794925697241347988566501120009057705907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH1) = N3.frac (-32031096714050711222222148141485885651315779609564389235595512024072713296465385915794925697241347988566501120009057705907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32031096714050711222222148141485885651315779609564389235595512024072713296465385915794925697241347988566501120009057705907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915464730857087551935537782848950258901114792543695082722639158389271296991889353475926223418436237936837989765561006841933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH1)) = N3.frac (8915464730857087551935537782848950258901114792543695082722639158389271296991889353475926223418436237936837989765561006841933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915464730857087551935537782848950258901114792543695082722639158389271296991889353475926223418436237936837989765561006841933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915464730857087551935537782848950258901114792543695082722639158389271296991889353475926223418436237936837989765561006841933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082F04AtanDown ^ 2)) * q11EdgeS004G029082F04AtanH1)) = q11EdgeS004G029082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F04AtanDown ^ 2) 0 5 q11EdgeS004G029082F04AtanH1 q11EdgeS004G029082F04AtanH0 q11EdgeS004G029082F04AtanH1_exact hBridge33
theorem q11EdgeS004G029082F04AtanP0_exact : (q11EdgeS004G029082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G029082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7c0c41ed38b792d2 : q11EdgeS004G029082F04AtanP1 = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanP1_exact : (q11EdgeS004G029082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G029082F04AtanP1 = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c0c41ed38b792d2
  have hBridge2 : q11EdgeS004G029082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge10 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13067584548717746328649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F04AtanP0 * (q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13067584548717746328649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13067584548717746328649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F04AtanP0 * (q11EdgeS004G029082F04AtanDown ^ 2)) = q11EdgeS004G029082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04AtanDown ^ 2) 0 q11EdgeS004G029082F04AtanP0 q11EdgeS004G029082F04AtanP1 q11EdgeS004G029082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d4e67ea14f56ab6f : q11EdgeS004G029082F04AtanP2 = N3.frac (170761765937886785971789964023593118318165201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanP2_exact : (q11EdgeS004G029082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G029082F04AtanP2 = N3.frac (170761765937886785971789964023593118318165201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4e67ea14f56ab6f
  have hBridge2 : q11EdgeS004G029082F04AtanP1 = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c0c41ed38b792d2
  have hBridge3 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge10 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13067584548717746328649 : Int) * (13067584548717746328649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (170761765937886785971789964023593118318165201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F04AtanP1 * (q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (170761765937886785971789964023593118318165201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170761765937886785971789964023593118318165201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (170761765937886785971789964023593118318165201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F04AtanP1 * (q11EdgeS004G029082F04AtanDown ^ 2)) = q11EdgeS004G029082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04AtanDown ^ 2) 1 q11EdgeS004G029082F04AtanP1 q11EdgeS004G029082F04AtanP2 q11EdgeS004G029082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fc5785a3757b0648 : q11EdgeS004G029082F04AtanP3 = N3.frac (2231443814081685722713883800580844022734469080989158690503621143449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanP3_exact : (q11EdgeS004G029082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G029082F04AtanP3 = N3.frac (2231443814081685722713883800580844022734469080989158690503621143449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc5785a3757b0648
  have hBridge2 : q11EdgeS004G029082F04AtanP2 = N3.frac (170761765937886785971789964023593118318165201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d4e67ea14f56ab6f
  have hBridge3 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge10 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170761765937886785971789964023593118318165201 : Int) * (13067584548717746328649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2231443814081685722713883800580844022734469080989158690503621143449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F04AtanP2 * (q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (2231443814081685722713883800580844022734469080989158690503621143449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2231443814081685722713883800580844022734469080989158690503621143449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2231443814081685722713883800580844022734469080989158690503621143449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F04AtanP2 * (q11EdgeS004G029082F04AtanDown ^ 2)) = q11EdgeS004G029082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04AtanDown ^ 2) 2 q11EdgeS004G029082F04AtanP2 q11EdgeS004G029082F04AtanP3 q11EdgeS004G029082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_10eb3b23ecd78878 : q11EdgeS004G029082F04AtanP4 = N3.frac (29159580706225631765071812232404681102810004520753072132209207683660470362602531127370401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanP4_exact : (q11EdgeS004G029082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G029082F04AtanP4 = N3.frac (29159580706225631765071812232404681102810004520753072132209207683660470362602531127370401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10eb3b23ecd78878
  have hBridge2 : q11EdgeS004G029082F04AtanP3 = N3.frac (2231443814081685722713883800580844022734469080989158690503621143449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_fc5785a3757b0648
  have hBridge3 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge10 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2231443814081685722713883800580844022734469080989158690503621143449 : Int) * (13067584548717746328649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (29159580706225631765071812232404681102810004520753072132209207683660470362602531127370401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F04AtanP3 * (q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (29159580706225631765071812232404681102810004520753072132209207683660470362602531127370401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29159580706225631765071812232404681102810004520753072132209207683660470362602531127370401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (29159580706225631765071812232404681102810004520753072132209207683660470362602531127370401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F04AtanP3 * (q11EdgeS004G029082F04AtanDown ^ 2)) = q11EdgeS004G029082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04AtanDown ^ 2) 3 q11EdgeS004G029082F04AtanP3 q11EdgeS004G029082F04AtanP4 q11EdgeS004G029082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7e19d31a366d9d6e : q11EdgeS004G029082F04AtanP5 = N3.frac (381045286283762175051628041455729682563593163065586499980544065681905467745297256813920912485668596315300918249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanP5_exact : (q11EdgeS004G029082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G029082F04AtanP5 = N3.frac (381045286283762175051628041455729682563593163065586499980544065681905467745297256813920912485668596315300918249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e19d31a366d9d6e
  have hBridge2 : q11EdgeS004G029082F04AtanP4 = N3.frac (29159580706225631765071812232404681102810004520753072132209207683660470362602531127370401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_10eb3b23ecd78878
  have hBridge3 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge10 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29159580706225631765071812232404681102810004520753072132209207683660470362602531127370401 : Int) * (13067584548717746328649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (381045286283762175051628041455729682563593163065586499980544065681905467745297256813920912485668596315300918249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F04AtanP4 * (q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (381045286283762175051628041455729682563593163065586499980544065681905467745297256813920912485668596315300918249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (381045286283762175051628041455729682563593163065586499980544065681905467745297256813920912485668596315300918249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (381045286283762175051628041455729682563593163065586499980544065681905467745297256813920912485668596315300918249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F04AtanP4 * (q11EdgeS004G029082F04AtanDown ^ 2)) = q11EdgeS004G029082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04AtanDown ^ 2) 4 q11EdgeS004G029082F04AtanP4 q11EdgeS004G029082F04AtanP5 q11EdgeS004G029082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14f8409f9792191a : q11EdgeS004G029082F04AtanP6 = N3.frac (4979341495403420797290703154737157514718143398159695640963161829694938186577910396953246821205145854549908675114264099748878235615601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanP6_exact : (q11EdgeS004G029082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G029082F04AtanP6 = N3.frac (4979341495403420797290703154737157514718143398159695640963161829694938186577910396953246821205145854549908675114264099748878235615601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14f8409f9792191a
  have hBridge2 : q11EdgeS004G029082F04AtanP5 = N3.frac (381045286283762175051628041455729682563593163065586499980544065681905467745297256813920912485668596315300918249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7e19d31a366d9d6e
  have hBridge3 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-114313536157 : Int) * (-114313536157 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13067584548717746328649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F04AtanDown ^ 2) = (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanDown) := pow_two q11EdgeS004G029082F04AtanDown
  have hBridge10 : (q11EdgeS004G029082F04AtanDown ^ 2) = N3.frac (13067584548717746328649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (381045286283762175051628041455729682563593163065586499980544065681905467745297256813920912485668596315300918249 : Int) * (13067584548717746328649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4979341495403420797290703154737157514718143398159695640963161829694938186577910396953246821205145854549908675114264099748878235615601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F04AtanP5 * (q11EdgeS004G029082F04AtanDown ^ 2)) = N3.frac (4979341495403420797290703154737157514718143398159695640963161829694938186577910396953246821205145854549908675114264099748878235615601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4979341495403420797290703154737157514718143398159695640963161829694938186577910396953246821205145854549908675114264099748878235615601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4979341495403420797290703154737157514718143398159695640963161829694938186577910396953246821205145854549908675114264099748878235615601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F04AtanP5 * (q11EdgeS004G029082F04AtanDown ^ 2)) = q11EdgeS004G029082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F04AtanDown ^ 2) 5 q11EdgeS004G029082F04AtanP5 q11EdgeS004G029082F04AtanP6 q11EdgeS004G029082F04AtanP5_exact hBridge19
def q11EdgeS004G029082F04AtanSeries : QI := ⟨((-16017128178795474067459907100111041782417557766384594435705906186158744066188830375430186784253816509424886730949682194498180315356307056493216701702345859028533 : Rat) / (45045 * 2 ^ 520)), ((-16017128178650910305501798383757652579621881919993915184726647146908943772149947054527838651867738146074670483406925041323141057828739085632369026706161195526603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G029082F04AtanShifted : QI := ⟨((2084695069742094199396102739408919250970890635095681631015528600358947990558910458859258155348404692483219283868655836338146506741163911423388919009509289591898607416547815899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2084695069755880874111844233297199405905491042494411013382773392567119404572301660586301395426589371535388792474265002827174633445780193515591089853170779052125371819354410533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G029082F04AtanPositive : QI := ⟨((21076677908704616055861124394568199051023941771437515544505008934105497749612399992022304552273297979951288033523588091583054582013951901891512682125444165091359547912791601627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21076677908718402730650590828422820061225914243783044528778053046795674090346928623587292965781006941665815992783607434451513554061831155683019948629660358316629904078229917221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G029082F04AtanValue : QI := ⟨((785828121599 : Rat) / 549755813888), ((767410275 : Rat) / 536870912)⟩
private theorem root158SharedFracBridge_3a14fc9ef78b2555 : q11EdgeS004G029082F04AtanSeries.lo = N3.frac (-16017128178795474067459907100111041782417557766384594435705906186158744066188830375430186784253816509424886730949682194498180315356307056493216701702345859028533) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d107a131e5080ce0 : q11EdgeS004G029082F04AtanSeries.hi = N3.frac (-16017128178650910305501798383757652579621881919993915184726647146908943772149947054527838651867738146074670483406925041323141057828739085632369026706161195526603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanSeries_exact : atser q11EdgeS004G029082F04AtanRatio = q11EdgeS004G029082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082F04AtanRatio q11EdgeS004G029082F04AtanDown q11EdgeS004G029082F04AtanUp q11EdgeS004G029082F04AtanH0 q11EdgeS004G029082F04AtanP6 q11EdgeS004G029082F04AtanSeries
    q11EdgeS004G029082F04AtanDown_exact q11EdgeS004G029082F04AtanUp_exact q11EdgeS004G029082F04AtanH0_exact q11EdgeS004G029082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F04AtanDown = N3.frac (-114313536157) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082F04AtanUp = N3.frac (-28578384039) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G029082F04AtanH0 = N3.frac (8915464730857087551935537782848950258901114792543695082722639158389271296991889353475926223418436237936837989765561006841933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_657b94aa01ac94c2
  have hBridge7 : q11EdgeS004G029082F04AtanP6 = N3.frac (4979341495403420797290703154737157514718143398159695640963161829694938186577910396953246821205145854549908675114264099748878235615601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14f8409f9792191a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-114313536157 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114313536156 rfl
  have hBridge11 : q11EdgeS004G029082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-114313536157 : Int) * (8915464730857087551935537782848950258901114792543695082722639158389271296991889353475926223418436237936837989765561006841933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1019158299867289951467897713672943089890387096925051241841197517434996014289564628944313645969807871025791784625316654109014632379271481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanH0) = N3.frac (-1019158299867289951467897713672943089890387096925051241841197517434996014289564628944313645969807871025791784625316654109014632379271481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G029082F04AtanDown) = N3.frac (114313536157) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-114313536157) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (114313536157 : Int) * (4979341495403420797290703154737157514718143398159695640963161829694938186577910396953246821205145854549908675114264099748878235615601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (569206134072849392612576562719000021390136745009439214913357690123874592671253972259621203134379754958549648293722395273090446807234370066785357 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G029082F04AtanDown) * q11EdgeS004G029082F04AtanP6) = N3.frac (569206134072849392612576562719000021390136745009439214913357690123874592671253972259621203134379754958549648293722395273090446807234370066785357) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (569206134072849392612576562719000021390136745009439214913357690123874592671253972259621203134379754958549648293722395273090446807234370066785357 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (569206134072849392612576562719000021390136745009439214913357690123874592671253972259621203134379754958549648293722395273090446807234370066785357 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G029082F04AtanDown) * q11EdgeS004G029082F04AtanP6) / (13 : Rat)) = N3.frac (569206134072849392612576562719000021390136745009439214913357690123874592671253972259621203134379754958549648293722395273090446807234370066785357) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1019158299867289951467897713672943089890387096925051241841197517434996014289564628944313645969807871025791784625316654109014632379271481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (569206134072849392612576562719000021390136745009439214913357690123874592671253972259621203134379754958549648293722395273090446807234370066785357 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16017128178795474067459907100111041782417557766384594435705906186158744066188830375430186784253816509424886730949682194498180315356307056493216701702345859028533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanH0) - (((-q11EdgeS004G029082F04AtanDown) * q11EdgeS004G029082F04AtanP6) / (13 : Rat))) = N3.frac (-16017128178795474067459907100111041782417557766384594435705906186158744066188830375430186784253816509424886730949682194498180315356307056493216701702345859028533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1019158299867289951467897713672943089890387096925051241841197517434996014289564628944313645969807871025791784625316654109014632379271481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (569206134072849392612576562719000021390136745009439214913357690123874592671253972259621203134379754958549648293722395273090446807234370066785357 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16017128178791529468950782253820236626837915096236360788062990772399394497396271924502974994226057334487165479247819445435504819157064539696842567517783036504523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanH0) + (((-q11EdgeS004G029082F04AtanDown) * q11EdgeS004G029082F04AtanP6) / (13 : Rat))) = N3.frac (-16017128178791529468950782253820236626837915096236360788062990772399394497396271924502974994226057334487165479247819445435504819157064539696842567517783036504523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28578384039 : Int) * 1099511627776 - (-114313536157 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G029082F04AtanUp - q11EdgeS004G029082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-16017128178791529468950782253820236626837915096236360788062990772399394497396271924502974994226057334487165479247819445435504819157064539696842567517783036504523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-16017128178650910305501798383757652579621881919993915184726647146908943772149947054527838651867738146074670483406925041323141057828739085632369026706161195526603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanH0) + (((-q11EdgeS004G029082F04AtanDown) * q11EdgeS004G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G029082F04AtanUp - q11EdgeS004G029082F04AtanDown)) = N3.frac (-16017128178650910305501798383757652579621881919993915184726647146908943772149947054527838651867738146074670483406925041323141057828739085632369026706161195526603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G029082F04AtanSeries.lo = N3.frac (-16017128178795474067459907100111041782417557766384594435705906186158744066188830375430186784253816509424886730949682194498180315356307056493216701702345859028533) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a14fc9ef78b2555
  have hBridge53 : q11EdgeS004G029082F04AtanSeries.hi = N3.frac (-16017128178650910305501798383757652579621881919993915184726647146908943772149947054527838651867738146074670483406925041323141057828739085632369026706161195526603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d107a131e5080ce0
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-16017128178795474067459907100111041782417557766384594435705906186158744066188830375430186784253816509424886730949682194498180315356307056493216701702345859028533 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16017128178795474067459907100111041782417557766384594435705906186158744066188830375430186784253816509424886730949682194498180315356307056493216701702345859028533 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanH0) - (((-q11EdgeS004G029082F04AtanDown) * q11EdgeS004G029082F04AtanP6) / (13 : Rat))) = q11EdgeS004G029082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-16017128178650910305501798383757652579621881919993915184726647146908943772149947054527838651867738146074670483406925041323141057828739085632369026706161195526603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-16017128178650910305501798383757652579621881919993915184726647146908943772149947054527838651867738146074670483406925041323141057828739085632369026706161195526603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G029082F04AtanDown * q11EdgeS004G029082F04AtanH0) + (((-q11EdgeS004G029082F04AtanDown) * q11EdgeS004G029082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G029082F04AtanUp - q11EdgeS004G029082F04AtanDown)) = q11EdgeS004G029082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1d3453cc9e189e3c : q11EdgeS004G029082F04AtanShifted.lo = N3.frac (2084695069742094199396102739408919250970890635095681631015528600358947990558910458859258155348404692483219283868655836338146506741163911423388919009509289591898607416547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5aaeffa348029a55 : q11EdgeS004G029082F04AtanShifted.hi = N3.frac (2084695069755880874111844233297199405905491042494411013382773392567119404572301660586301395426589371535388792474265002827174633445780193515591089853170779052125371819354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanShifted_exact : atanS q11EdgeS004G029082F04AtanReduced = q11EdgeS004G029082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082F04AtanReduced q11EdgeS004G029082F04AtanRatio q11EdgeS004G029082F04AtanIndex q11EdgeS004G029082F04AtanSeries q11EdgeS004G029082F04AtanShifted
    q11EdgeS004G029082F04AtanIndex_exact q11EdgeS004G029082F04AtanRatio_exact q11EdgeS004G029082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082F04AtanSeries.lo = N3.frac (-16017128178795474067459907100111041782417557766384594435705906186158744066188830375430186784253816509424886730949682194498180315356307056493216701702345859028533) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a14fc9ef78b2555
  have hBridge9 : q11EdgeS004G029082F04AtanSeries.hi = N3.frac (-16017128178650910305501798383757652579621881919993915184726647146908943772149947054527838651867738146074670483406925041323141057828739085632369026706161195526603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d107a131e5080ce0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16017128178795474067459907100111041782417557766384594435705906186158744066188830375430186784253816509424886730949682194498180315356307056493216701702345859028533 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2084695069742094199396102739408919250970890635095681631015528600358947990558910458859258155348404692483219283868655836338146506741163911423388919009509289591898607416547815899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G029082F04AtanSeries.lo) = N3.frac (2084695069742094199396102739408919250970890635095681631015528600358947990558910458859258155348404692483219283868655836338146506741163911423388919009509289591898607416547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-16017128178650910305501798383757652579621881919993915184726647146908943772149947054527838651867738146074670483406925041323141057828739085632369026706161195526603 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2084695069755880874111844233297199405905491042494411013382773392567119404572301660586301395426589371535388792474265002827174633445780193515591089853170779052125371819354410533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G029082F04AtanSeries.hi) = N3.frac (2084695069755880874111844233297199405905491042494411013382773392567119404572301660586301395426589371535388792474265002827174633445780193515591089853170779052125371819354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082F04AtanShifted.lo = N3.frac (2084695069742094199396102739408919250970890635095681631015528600358947990558910458859258155348404692483219283868655836338146506741163911423388919009509289591898607416547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d3453cc9e189e3c
  have hBridge21 : q11EdgeS004G029082F04AtanShifted.hi = N3.frac (2084695069755880874111844233297199405905491042494411013382773392567119404572301660586301395426589371535388792474265002827174633445780193515591089853170779052125371819354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5aaeffa348029a55
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2084695069742094199396102739408919250970890635095681631015528600358947990558910458859258155348404692483219283868655836338146506741163911423388919009509289591898607416547815899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2084695069742094199396102739408919250970890635095681631015528600358947990558910458859258155348404692483219283868655836338146506741163911423388919009509289591898607416547815899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G029082F04AtanSeries.lo) = q11EdgeS004G029082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2084695069755880874111844233297199405905491042494411013382773392567119404572301660586301395426589371535388792474265002827174633445780193515591089853170779052125371819354410533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2084695069755880874111844233297199405905491042494411013382773392567119404572301660586301395426589371535388792474265002827174633445780193515591089853170779052125371819354410533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G029082F04AtanSeries.hi) = q11EdgeS004G029082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9e4f385ad1ed0194 : q11EdgeS004G029082F04AtanPositive.lo = N3.frac (21076677908704616055861124394568199051023941771437515544505008934105497749612399992022304552273297979951288033523588091583054582013951901891512682125444165091359547912791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_098b58b092ca53c5 : q11EdgeS004G029082F04AtanPositive.hi = N3.frac (21076677908718402730650590828422820061225914243783044528778053046795674090346928623587292965781006941665815992783607434451513554061831155683019948629660358316629904078229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F04AtanPositive_exact : atanP q11EdgeS004G029082F04AtanMagnitude = q11EdgeS004G029082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082F04AtanMagnitude q11EdgeS004G029082F04AtanReduced q11EdgeS004G029082F04AtanShifted q11EdgeS004G029082F04AtanPositive
    q11EdgeS004G029082F04AtanReduced_exact q11EdgeS004G029082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F04AtanMagnitude = N3.frac (2492245692948032809421) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (1 : Int) * 354728662912500000000 < (2492245692948032809421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2137517030035532809420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082F04AtanShifted.lo = N3.frac (2084695069742094199396102739408919250970890635095681631015528600358947990558910458859258155348404692483219283868655836338146506741163911423388919009509289591898607416547815899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d3453cc9e189e3c
  have hBridge24 : q11EdgeS004G029082F04AtanShifted.hi = N3.frac (2084695069755880874111844233297199405905491042494411013382773392567119404572301660586301395426589371535388792474265002827174633445780193515591089853170779052125371819354410533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5aaeffa348029a55
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2084695069755880874111844233297199405905491042494411013382773392567119404572301660586301395426589371535388792474265002827174633445780193515591089853170779052125371819354410533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21076677908704616055861124394568199051023941771437515544505008934105497749612399992022304552273297979951288033523588091583054582013951901891512682125444165091359547912791601627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082F04AtanShifted.hi) = N3.frac (21076677908704616055861124394568199051023941771437515544505008934105497749612399992022304552273297979951288033523588091583054582013951901891512682125444165091359547912791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2084695069742094199396102739408919250970890635095681631015528600358947990558910458859258155348404692483219283868655836338146506741163911423388919009509289591898607416547815899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21076677908718402730650590828422820061225914243783044528778053046795674090346928623587292965781006941665815992783607434451513554061831155683019948629660358316629904078229917221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082F04AtanShifted.lo) = N3.frac (21076677908718402730650590828422820061225914243783044528778053046795674090346928623587292965781006941665815992783607434451513554061831155683019948629660358316629904078229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082F04AtanPositive.lo = N3.frac (21076677908704616055861124394568199051023941771437515544505008934105497749612399992022304552273297979951288033523588091583054582013951901891512682125444165091359547912791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e4f385ad1ed0194
  have hBridge46 : q11EdgeS004G029082F04AtanPositive.hi = N3.frac (21076677908718402730650590828422820061225914243783044528778053046795674090346928623587292965781006941665815992783607434451513554061831155683019948629660358316629904078229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_098b58b092ca53c5
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21076677908704616055861124394568199051023941771437515544505008934105497749612399992022304552273297979951288033523588091583054582013951901891512682125444165091359547912791601627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21076677908704616055861124394568199051023941771437515544505008934105497749612399992022304552273297979951288033523588091583054582013951901891512682125444165091359547912791601627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082F04AtanShifted.hi) = q11EdgeS004G029082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21076677908718402730650590828422820061225914243783044528778053046795674090346928623587292965781006941665815992783607434451513554061831155683019948629660358316629904078229917221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21076677908718402730650590828422820061225914243783044528778053046795674090346928623587292965781006941665815992783607434451513554061831155683019948629660358316629904078229917221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082F04AtanShifted.lo) = q11EdgeS004G029082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082F04AtanValue_exact : atanI q11EdgeS004G029082F04AtanArgument = q11EdgeS004G029082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082F04AtanArgument q11EdgeS004G029082F04AtanMagnitude q11EdgeS004G029082F04AtanPositive q11EdgeS004G029082F04AtanValue
    q11EdgeS004G029082F04AtanMagnitude_exact q11EdgeS004G029082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F04AtanArgument = N3.frac (2492245692948032809421) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (0 : Int) * 354728662912500000000 ≤ (2492245692948032809421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2492245692948032809421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082F04AtanPositive.lo = N3.frac (21076677908704616055861124394568199051023941771437515544505008934105497749612399992022304552273297979951288033523588091583054582013951901891512682125444165091359547912791601627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e4f385ad1ed0194
  have hBridge10 : q11EdgeS004G029082F04AtanPositive.hi = N3.frac (21076677908718402730650590828422820061225914243783044528778053046795674090346928623587292965781006941665815992783607434451513554061831155683019948629660358316629904078229917221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_098b58b092ca53c5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1571656243198 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21076677908704616055861124394568199051023941771437515544505008934105497749612399992022304552273297979951288033523588091583054582013951901891512682125444165091359547912791601627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10801287092923944393557818310008473051288121117977914010514309158494047214827883977196259348765360200543431486365557551331956764068661210264868262795206262472957197164899991552 rfl
  have hInt13 : (21076677908704616055861124394568199051023941771437515544505008934105497749612399992022304552273297979951288033523588091583054582013951901891512682125444165091359547912791601627 : Int) * 1099511627776 < ((1571656243198 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3943700900344226659916594679351447329871742978423071333713176809094987471076972555275430782116675075342737582287036788529062368042279542743850089731137929527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G029082F04AtanPositive.lo) = N3.frac (1571656243198) 1099511627776 := root129_rdn_cert (1571656243198 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1571656243200 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21076677908718402730650590828422820061225914243783044528778053046795674090346928623587292965781006941665815992783607434451513554061831155683019948629660358316629904078229917221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11214908339040354126091586387388808264703975235419565048916189956409803709021212311165435637086825238104542532258144616506340176958094775839137690404014835613317128443444330495 rfl
  have hInt17 : (21076677908718402730650590828422820061225914243783044528778053046795674090346928623587292965781006941665815992783607434451513554061831155683019948629660358316629904078229917221 : Int) * 1099511627776 ≤ (1571656243200 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3530079654227816927382826601971112116455888860981420295311296011179230976883644221306254493795210037781626536394449723354678955152845977169580662122329356386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G029082F04AtanPositive.hi) = N3.frac (1571656243200) 1099511627776 := root129_rup_cert (1571656243200 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082F04AtanValue.lo = N3.frac (785828121599) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G029082F04AtanValue.hi = N3.frac (767410275) (536870912) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1571656243198 : Int) * 549755813888 = (785828121599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082F04AtanPositive.lo) = q11EdgeS004G029082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1571656243200 : Int) * 536870912 = (767410275 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082F04AtanPositive.hi) = q11EdgeS004G029082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082F04 : EV := ⟨⟨((1883183451571 : Rat) / 274877906944), ((7532733806351 : Rat) / 1099511627776)⟩, ⟨((1026206101525 : Rat) / 549755813888), ((513103050765 : Rat) / 274877906944)⟩, ⟨((785828121599 : Rat) / 549755813888), ((767410275 : Rat) / 536870912)⟩⟩
theorem q11EdgeS004G029082F04AtU_exact : edge q11EdgeS004G029082F04U q11EdgeS004G029082Y = q11EdgeS004G029082F04 := by
  refine q11Edge082_exact q11EdgeS004G029082F04U q11EdgeS004G029082Y q11EdgeS004G029082F04LogArgument q11EdgeS004G029082F04AtanArgument q11EdgeS004G029082F04LogValue q11EdgeS004G029082F04AtanValue q11EdgeS004G029082F04
    q11EdgeS004G029082F04LogArgument_exact q11EdgeS004G029082F04AtanArgument_exact q11EdgeS004G029082F04LogValue_exact q11EdgeS004G029082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F04U = N3.frac (2492245692948032809421) (389284149374231645000) := rfl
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
  have hInt17 : 0 < (389284149374231645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389284149374231644999 rfl
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (2492245692948032809421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2492245692948032809421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082F04LogValue.lo = N3.frac (1026206101525) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G029082F04LogValue.hi = N3.frac (513103050765) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1026206101525 : Int) * (549755813888 : Int) = (1026206101525 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.lo) = N3.frac (1026206101525) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (513103050765 : Int) * (274877906944 : Int) = (513103050765 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.hi) = N3.frac (513103050765) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082F04AtanValue.lo = N3.frac (785828121599) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G029082F04AtanValue.hi = N3.frac (767410275) (536870912) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1026206101525 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (476450287637 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.lo) - (1 : Rat)) = N3.frac (476450287637) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5784087145214283348422164480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2492245692948032809421 : Int) * (476450287637 : Int) * (5784087145214283348422164480000 : Int) = (32092734520734178771404017660221 : Int) * 389284149374231645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.lo) - (1 : Rat))) = N3.frac (32092734520734178771404017660221) (5784087145214283348422164480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (785828121599 : Int) * (1337570152330803024322625536 : Int) = (1742223492836592071856796875 : Int) * 77856829874846329 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082F04AtanValue.lo) = N3.frac (1742223492836592071856796875) (1337570152330803024322625536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5784087145214283348422164480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (214011224372928483891620085760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((32092734520734178771404017660221 : Int) * 1337570152330803024322625536 + (1742223492836592071856796875 : Int) * 5784087145214283348422164480000) * (214011224372928483891620085760000 : Int) = (1466186936121019346039036153428177 : Int) * 5784087145214283348422164480000 * 1337570152330803024322625536 := rfl
  have hBridge57 : ((q11EdgeS004G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F04AtanValue.lo)) = N3.frac (1466186936121019346039036153428177) (214011224372928483891620085760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((513103050765 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (238225143821 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.hi) - (1 : Rat)) = N3.frac (238225143821) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (107005612186464241945810042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2492245692948032809421 : Int) * (238225143821 : Int) * (107005612186464241945810042880000 : Int) = (593715588639812921503344408737641 : Int) * 389284149374231645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.hi) - (1 : Rat))) = N3.frac (593715588639812921503344408737641) (107005612186464241945810042880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1306220851885549828440064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (767410275 : Int) * (1306220851885549828440064 : Int) = (1701390129725399537109375 : Int) * 77856829874846329 * 536870912 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082F04AtanValue.hi) = N3.frac (1701390129725399537109375) (1306220851885549828440064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (107005612186464241945810042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1306220851885549828440064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (107005612186464241945810042880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((593715588639812921503344408737641 : Int) * 1306220851885549828440064 + (1701390129725399537109375 : Int) * 107005612186464241945810042880000) * (107005612186464241945810042880000 : Int) = (733093468066917651583344408737641 : Int) * 107005612186464241945810042880000 * 1306220851885549828440064 := rfl
  have hBridge77 : ((q11EdgeS004G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F04AtanValue.hi)) = N3.frac (733093468066917651583344408737641) (107005612186464241945810042880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (214011224372928483891620085760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7532733806284 : Int) * 214011224372928483891620085760000 ≤ (1466186936121019346039036153428177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139382939122909555737269058404352 rfl
  have hInt80 : (1466186936121019346039036153428177 : Int) * 1099511627776 < ((7532733806284 : Int)+1) * 214011224372928483891620085760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74628285250018928154351027355647 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F04AtanValue.lo))) = N3.frac (7532733806284) 1099511627776 := root129_rdn_cert (7532733806284 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (107005612186464241945810042880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7532733806351 : Int)-1) * 107005612186464241945810042880000 < (733093468066917651583344408737641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52968006721219843632816944316415 rfl
  have hInt84 : (733093468066917651583344408737641 : Int) * 1099511627776 ≤ (7532733806351 : Int) * 107005612186464241945810042880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54037605465244398312993098563584 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F04AtanValue.hi))) = N3.frac (7532733806351) 1099511627776 := root129_rup_cert (7532733806351 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082F04.g.lo = N3.frac (1883183451571) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7532733806284 : Int) * 274877906944 = (1883183451571 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F04AtanValue.lo))) = q11EdgeS004G029082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082F04.g.hi = N3.frac (7532733806351) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7532733806351 : Int) * 1099511627776 = (7532733806351 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F04AtanValue.hi))) = q11EdgeS004G029082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082F04.l.lo = N3.frac (1026206101525) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1026206101525 : Int) * 549755813888 = (1026206101525 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.lo) = q11EdgeS004G029082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082F04.l.hi = N3.frac (513103050765) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (513103050765 : Int) * 274877906944 = (513103050765 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F04LogValue.hi) = q11EdgeS004G029082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082F04.a.lo = N3.frac (785828121599) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (785828121599 : Int) * 549755813888 = (785828121599 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G029082F04AtanValue.lo = q11EdgeS004G029082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082F04.a.hi = N3.frac (767410275) (536870912) := rfl
  have hInt112 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (536870912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (767410275 : Int) * 536870912 = (767410275 : Int) * 536870912 := rfl
  have hBridge115 : q11EdgeS004G029082F04AtanValue.hi = q11EdgeS004G029082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082F04_exact : edge (q11EdgeS004G029082X + frequencyEdge 4) q11EdgeS004G029082Y = q11EdgeS004G029082F04 := by
  rw [q11EdgeS004G029082F04U_exact]
  exact q11EdgeS004G029082F04AtU_exact

end Li2Lean.P0.Q11Data
end
