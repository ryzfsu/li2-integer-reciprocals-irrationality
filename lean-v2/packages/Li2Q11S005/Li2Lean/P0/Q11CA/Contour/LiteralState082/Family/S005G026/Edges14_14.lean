/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G026.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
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
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G026082E0U : Rat := ((1421624499227348399089 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082E0LogArgument : Rat := ((71254636086992009810834015657390331216029921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082E0AtanArgument : Rat := ((1421624499227348399089 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082E0U_exact : q11EdgeS005G026082X = q11EdgeS005G026082E0U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E0U = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1421624499227348399089 : Int) * 11811754332707400805000 = (1421624499227348399089 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082X = q11EdgeS005G026082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G026082E0LogArgument_exact : q11EdgeS005G026082E0U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082E0LogArgument := by
  have hBridge1 : q11EdgeS005G026082E0U = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1421624499227348399089 : Int) * (1421624499227348399089 : Int) * (139517540416232055270338490418914648025000000 : Int) = (2021016216803409108958390657390331216029921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E0U * q11EdgeS005G026082E0U) = N3.frac (2021016216803409108958390657390331216029921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0U ^ 2) = (q11EdgeS005G026082E0U * q11EdgeS005G026082E0U) := pow_two q11EdgeS005G026082E0U
  have hBridge8 : (q11EdgeS005G026082E0U ^ 2) = N3.frac (2021016216803409108958390657390331216029921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1664134848745000000 : Int) * (1664134848745000000 : Int) * (5580701616649282210813539616756585921 : Int) = (2769344794807544028075025000000000000 : Int) * 2362350866541480161 * 2362350866541480161 := by decide +kernel
  have hBridge14 : (q11EdgeS005G026082Y * q11EdgeS005G026082Y) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G026082Y ^ 2) = (q11EdgeS005G026082Y * q11EdgeS005G026082Y) := pow_two q11EdgeS005G026082Y
  have hBridge16 : (q11EdgeS005G026082Y ^ 2) = N3.frac (2769344794807544028075025000000000000) (5580701616649282210813539616756585921) := hBridge15.trans hBridge14
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5580701616649282210813539616756585921 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2021016216803409108958390657390331216029921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (71254636086992009810834015657390331216029921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082E0U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (71254636086992009810834015657390331216029921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082E0LogArgument = N3.frac (71254636086992009810834015657390331216029921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71254636086992009810834015657390331216029921 : Int) * 139517540416232055270338490418914648025000000 = (71254636086992009810834015657390331216029921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082E0U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082E0AtanArgument_exact : q11EdgeS005G026082E0U / q11EdgeS005G026082Y = q11EdgeS005G026082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G026082E0U = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1421624499227348399089 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (1421624499227348399089 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E0U / q11EdgeS005G026082Y) = N3.frac (1421624499227348399089) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082E0AtanArgument = N3.frac (1421624499227348399089) (8320674243725000000000) := by simp only [q11EdgeS005G026082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1421624499227348399089 : Int) * 8320674243725000000000 = (1421624499227348399089 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082E0U / q11EdgeS005G026082Y) = q11EdgeS005G026082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082E0LogK : Int := -1
def q11EdgeS005G026082E0LogDown : Rat := ((1123088905909 : Rat) / 1099511627776)
def q11EdgeS005G026082E0LogUp : Rat := ((561544452955 : Rat) / 549755813888)
def q11EdgeS005G026082E0LogY : Rat := ((23577278133 : Rat) / 2222600533685)
theorem q11EdgeS005G026082E0LogK_exact : logRed q11EdgeS005G026082E0LogArgument = q11EdgeS005G026082E0LogK := by
  have hBridge1 : q11EdgeS005G026082E0LogArgument = N3.frac (71254636086992009810834015657390331216029921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-11370348149032235615028528457002410814551519 : Int) * 71254636086992009810834015657390331216029921 + (5807083590526329526286613668085183315166532 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082E0LogArgument.num = (71254636086992009810834015657390331216029921 : Int) ∧ q11EdgeS005G026082E0LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (-11370348149032235615028528457002410814551519) (5807083590526329526286613668085183315166532) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 71254636086992009810834015657390331216029921 := by decide +kernel
  have hInt6 : (71254636086992009810834015657390331216029921 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 71254636086992009810834015657390331216029921 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (69758770208116027635169245209457324012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (71254636086992009810834015657390331216029921 : Int) * 2 * (69758770208116027635169245209457324012500000 : Int) = (71254636086992009810834015657390331216029921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G026082E0LogArgument / pow2z (-1 : Int)) = N3.frac (71254636086992009810834015657390331216029921) (69758770208116027635169245209457324012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (69758770208116027635169245209457324012500000 : Int) := by decide +kernel
  have hInt41 : 0 < (3 : Int) := by decide +kernel
  have hInt42 : (71254636086992009810834015657390331216029921 : Int) * 3 ≤ (4 : Int) * 69758770208116027635169245209457324012500000 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082E0LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : 0 < (69758770208116027635169245209457324012500000 : Int) := by decide +kernel
  have hInt46 : (2 : Int) * 69758770208116027635169245209457324012500000 ≤ (71254636086992009810834015657390331216029921 : Int) * 3 := by decide +kernel
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082E0LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (145 : Int) - 146 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082E0LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 71254636086992009810834015657390331216029921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS005G026082E0LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS005G026082E0LogDown_exact : rdn (q11EdgeS005G026082E0LogArgument / pow2z q11EdgeS005G026082E0LogK) = q11EdgeS005G026082E0LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G026082E0LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G026082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G026082E0LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G026082E0LogArgument = N3.frac (71254636086992009810834015657390331216029921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (69758770208116027635169245209457324012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (71254636086992009810834015657390331216029921 : Int) * 2 * (69758770208116027635169245209457324012500000 : Int) = (71254636086992009810834015657390331216029921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082E0LogArgument / pow2z q11EdgeS005G026082E0LogK) = N3.frac (71254636086992009810834015657390331216029921) (69758770208116027635169245209457324012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (69758770208116027635169245209457324012500000 : Nat) := by decide +kernel
  have hInt18 : (1123088905909 : Int) * 69758770208116027635169245209457324012500000 ≤ (71254636086992009810834015657390331216029921 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (71254636086992009810834015657390331216029921 : Int) * 1099511627776 < ((1123088905909 : Int)+1) * 69758770208116027635169245209457324012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G026082E0LogArgument / pow2z q11EdgeS005G026082E0LogK)) = N3.frac (1123088905909) 1099511627776 := root129_rdn_cert (1123088905909 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G026082E0LogDown = N3.frac (1123088905909) (1099511627776) := by simp only [q11EdgeS005G026082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1123088905909 : Int) * 1099511627776 = (1123088905909 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G026082E0LogArgument / pow2z q11EdgeS005G026082E0LogK)) = q11EdgeS005G026082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G026082E0LogUp_exact : rup (q11EdgeS005G026082E0LogArgument / pow2z q11EdgeS005G026082E0LogK) = q11EdgeS005G026082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := by decide +kernel
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := by decide +kernel
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS005G026082E0LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G026082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G026082E0LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G026082E0LogArgument = N3.frac (71254636086992009810834015657390331216029921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (69758770208116027635169245209457324012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (71254636086992009810834015657390331216029921 : Int) * 2 * (69758770208116027635169245209457324012500000 : Int) = (71254636086992009810834015657390331216029921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G026082E0LogArgument / pow2z q11EdgeS005G026082E0LogK) = N3.frac (71254636086992009810834015657390331216029921) (69758770208116027635169245209457324012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (69758770208116027635169245209457324012500000 : Nat) := by decide +kernel
  have hInt25 : ((1123088905910 : Int)-1) * 69758770208116027635169245209457324012500000 < (71254636086992009810834015657390331216029921 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (71254636086992009810834015657390331216029921 : Int) * 1099511627776 ≤ (1123088905910 : Int) * 69758770208116027635169245209457324012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G026082E0LogArgument / pow2z q11EdgeS005G026082E0LogK)) = N3.frac (1123088905910) 1099511627776 := root129_rup_cert (1123088905910 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G026082E0LogUp = N3.frac (561544452955) (549755813888) := by simp only [q11EdgeS005G026082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1123088905910 : Int) * 549755813888 = (561544452955 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G026082E0LogArgument / pow2z q11EdgeS005G026082E0LogK)) = q11EdgeS005G026082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G026082E0LogY_exact : logCoordinate q11EdgeS005G026082E0LogDown = q11EdgeS005G026082E0LogY := by
  have hBridge1 : q11EdgeS005G026082E0LogDown = N3.frac (1123088905909) (1099511627776) := by simp only [q11EdgeS005G026082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1123088905909 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (23577278133 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082E0LogDown - (1 : Rat)) = N3.frac (23577278133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1123088905909 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2222600533685 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082E0LogDown + (1 : Rat)) = N3.frac (2222600533685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23577278133 : Int) * 1099511627776 * (2222600533685 : Int) = (23577278133 : Int) * 1099511627776 * (2222600533685 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082E0LogDown - (1 : Rat)) / (q11EdgeS005G026082E0LogDown + (1 : Rat))) = N3.frac (23577278133) (2222600533685) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082E0LogDown = ((q11EdgeS005G026082E0LogDown - (1 : Rat)) / (q11EdgeS005G026082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082E0LogDown = N3.frac (23577278133) (2222600533685) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (23577278133 : Int) * 2222600533685 = (23577278133 : Int) * 2222600533685 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082E0LogDown = q11EdgeS005G026082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082E0LogH0 : Rat := ((32361088349621879462741727790212092950897637794674202918730142754875552318292670597712446341498598644993754176597006041514724 : Rat) / 32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875)
def q11EdgeS005G026082E0LogH1 : Rat := ((6551086340887527073995384748357643850801580473038240988470580646334641452405459485160384074453949323 : Rat) / 19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625)
def q11EdgeS005G026082E0LogH2 : Rat := ((265232095131574631041223630477568835631116018054814939542963482727794144544 : Rat) / 1326053880947835665190416692745249991892013577398184551287915188434779671875)
def q11EdgeS005G026082E0LogH3 : Rat := ((38351143240867412103032907996105806618807263816321 : Rat) / 268434506446530868706577912609027491550050862606875)
def q11EdgeS005G026082E0LogH4 : Rat := ((54344487448102762576162676 : Rat) / 489055360101347835148243275)
def q11EdgeS005G026082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082E0LogP1 : Rat := ((555888044160839965689 : Rat) / 4939953132336846819679225)
def q11EdgeS005G026082E0LogP2 : Rat := ((309011517640963963873640139194838697244721 : Rat) / 24403136949684624427870719328093408322731896600625)
def q11EdgeS005G026082E0LogP3 : Rat := ((171775808164608354047082942307228333826507186166454384476377769 : Rat) / 120550352813439605926401517522295453808364870672562231935265017130434515625)
def q11EdgeS005G026082E0LogP4 : Rat := ((95488118034771783048688274433985590283427886779358240103522060856458050596962367841 : Rat) / 595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625)
def q11EdgeS005G026082E0LogP5 : Rat := ((53080703174948716093747557335339830783258991833537864761326991972035342590605725812825246215170637007449 : Rat) / 2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625)
def q11EdgeS005G026082E0LogP6 : Rat := ((29506928270604330067071395137772869838640447566091779484217549779432584854453452647060121545831362769705860407314370797417361 : Rat) / 14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625)
theorem q11EdgeS005G026082E0LogH6_exact : hsum (q11EdgeS005G026082E0LogY ^ 2) 6 0 = q11EdgeS005G026082E0LogH6 := by
  have hBridge1 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge8 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082E0LogH5_exact : hsum (q11EdgeS005G026082E0LogY ^ 2) 5 1 = q11EdgeS005G026082E0LogH5 := by
  have hBridge1 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge8 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (555888044160839965689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4939953132336846819679225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH6)) = q11EdgeS005G026082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 5 0 q11EdgeS005G026082E0LogH6 q11EdgeS005G026082E0LogH5 q11EdgeS005G026082E0LogH6_exact hBridge32
theorem q11EdgeS005G026082E0LogH4_exact : hsum (q11EdgeS005G026082E0LogY ^ 2) 4 2 = q11EdgeS005G026082E0LogH4 := by
  have hBridge1 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge8 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E0LogH4 = N3.frac (54344487448102762576162676) (489055360101347835148243275) := by simp only [q11EdgeS005G026082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (54339484455705315016471475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (555888044160839965689 : Int) * (1 : Int) * (54339484455705315016471475 : Int) = (555888044160839965689 : Int) * 4939953132336846819679225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH5) = N3.frac (555888044160839965689) (54339484455705315016471475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (54339484455705315016471475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (489055360101347835148243275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 54339484455705315016471475 + (555888044160839965689 : Int) * 9) * (489055360101347835148243275 : Int) = (54344487448102762576162676 : Int) * 9 * 54339484455705315016471475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH5)) = N3.frac (54344487448102762576162676) (489055360101347835148243275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489055360101347835148243275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (489055360101347835148243275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54344487448102762576162676 : Int) * 489055360101347835148243275 = (54344487448102762576162676 : Int) * 489055360101347835148243275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH5)) = q11EdgeS005G026082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 4 1 q11EdgeS005G026082E0LogH5 q11EdgeS005G026082E0LogH4 q11EdgeS005G026082E0LogH5_exact hBridge32
theorem q11EdgeS005G026082E0LogH3_exact : hsum (q11EdgeS005G026082E0LogY ^ 2) 3 3 = q11EdgeS005G026082E0LogH3 := by
  have hBridge1 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge8 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E0LogH3 = N3.frac (38351143240867412103032907996105806618807263816321) (268434506446530868706577912609027491550050862606875) := by simp only [q11EdgeS005G026082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E0LogH4 = N3.frac (54344487448102762576162676) (489055360101347835148243275) := by simp only [q11EdgeS005G026082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (489055360101347835148243275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (268434506446530868706577912609027491550050862606875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (555888044160839965689 : Int) * (54344487448102762576162676 : Int) * (268434506446530868706577912609027491550050862606875 : Int) = (3356605648716573521777623387593540228569158196 : Int) * 4939953132336846819679225 * 489055360101347835148243275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH4) = N3.frac (3356605648716573521777623387593540228569158196) (268434506446530868706577912609027491550050862606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (268434506446530868706577912609027491550050862606875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (268434506446530868706577912609027491550050862606875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 268434506446530868706577912609027491550050862606875 + (3356605648716573521777623387593540228569158196 : Int) * 7) * (268434506446530868706577912609027491550050862606875 : Int) = (38351143240867412103032907996105806618807263816321 : Int) * 7 * 268434506446530868706577912609027491550050862606875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH4)) = N3.frac (38351143240867412103032907996105806618807263816321) (268434506446530868706577912609027491550050862606875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (268434506446530868706577912609027491550050862606875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (268434506446530868706577912609027491550050862606875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (38351143240867412103032907996105806618807263816321 : Int) * 268434506446530868706577912609027491550050862606875 = (38351143240867412103032907996105806618807263816321 : Int) * 268434506446530868706577912609027491550050862606875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH4)) = q11EdgeS005G026082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 3 2 q11EdgeS005G026082E0LogH4 q11EdgeS005G026082E0LogH3 q11EdgeS005G026082E0LogH4_exact hBridge32
theorem q11EdgeS005G026082E0LogH2_exact : hsum (q11EdgeS005G026082E0LogY ^ 2) 2 4 = q11EdgeS005G026082E0LogH2 := by
  have hBridge1 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge8 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E0LogH2 = N3.frac (265232095131574631041223630477568835631116018054814939542963482727794144544) (1326053880947835665190416692745249991892013577398184551287915188434779671875) := by simp only [q11EdgeS005G026082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E0LogH3 = N3.frac (38351143240867412103032907996105806618807263816321) (268434506446530868706577912609027491550050862606875) := by simp only [q11EdgeS005G026082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (268434506446530868706577912609027491550050862606875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1326053880947835665190416692745249991892013577398184551287915188434779671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (555888044160839965689 : Int) * (38351143240867412103032907996105806618807263816321 : Int) * (1326053880947835665190416692745249991892013577398184551287915188434779671875 : Int) = (21318942007498003140291928518837252713302575178029285380445040838210169 : Int) * 4939953132336846819679225 * 268434506446530868706577912609027491550050862606875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH3) = N3.frac (21318942007498003140291928518837252713302575178029285380445040838210169) (1326053880947835665190416692745249991892013577398184551287915188434779671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1326053880947835665190416692745249991892013577398184551287915188434779671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1326053880947835665190416692745249991892013577398184551287915188434779671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1326053880947835665190416692745249991892013577398184551287915188434779671875 + (21318942007498003140291928518837252713302575178029285380445040838210169 : Int) * 5) * (1326053880947835665190416692745249991892013577398184551287915188434779671875 : Int) = (265232095131574631041223630477568835631116018054814939542963482727794144544 : Int) * 5 * 1326053880947835665190416692745249991892013577398184551287915188434779671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH3)) = N3.frac (265232095131574631041223630477568835631116018054814939542963482727794144544) (1326053880947835665190416692745249991892013577398184551287915188434779671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1326053880947835665190416692745249991892013577398184551287915188434779671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1326053880947835665190416692745249991892013577398184551287915188434779671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (265232095131574631041223630477568835631116018054814939542963482727794144544 : Int) * 1326053880947835665190416692745249991892013577398184551287915188434779671875 = (265232095131574631041223630477568835631116018054814939542963482727794144544 : Int) * 1326053880947835665190416692745249991892013577398184551287915188434779671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH3)) = q11EdgeS005G026082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 2 3 q11EdgeS005G026082E0LogH3 q11EdgeS005G026082E0LogH2 q11EdgeS005G026082E0LogH3_exact hBridge32
theorem q11EdgeS005G026082E0LogH1_exact : hsum (q11EdgeS005G026082E0LogY ^ 2) 1 5 = q11EdgeS005G026082E0LogH1 := by
  have hBridge1 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge8 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E0LogH1 = N3.frac (6551086340887527073995384748357643850801580473038240988470580646334641452405459485160384074453949323) (19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625) := by simp only [q11EdgeS005G026082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E0LogH2 = N3.frac (265232095131574631041223630477568835631116018054814939542963482727794144544) (1326053880947835665190416692745249991892013577398184551287915188434779671875) := by simp only [q11EdgeS005G026082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1326053880947835665190416692745249991892013577398184551287915188434779671875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6550644022835692955399274413752913947494625692713179176042992953443318504023413877801570738254296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (555888044160839965689 : Int) * (265232095131574631041223630477568835631116018054814939542963482727794144544 : Int) * (6550644022835692955399274413752913947494625692713179176042992953443318504023413877801570738254296875 : Int) = (147439350611372865370111534909967768984926775020604142529230963774316127348535786271112066550816 : Int) * 4939953132336846819679225 * 1326053880947835665190416692745249991892013577398184551287915188434779671875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH2) = N3.frac (147439350611372865370111534909967768984926775020604142529230963774316127348535786271112066550816) (6550644022835692955399274413752913947494625692713179176042992953443318504023413877801570738254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6550644022835692955399274413752913947494625692713179176042992953443318504023413877801570738254296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6550644022835692955399274413752913947494625692713179176042992953443318504023413877801570738254296875 + (147439350611372865370111534909967768984926775020604142529230963774316127348535786271112066550816 : Int) * 3) * (19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625 : Int) = (6551086340887527073995384748357643850801580473038240988470580646334641452405459485160384074453949323 : Int) * 3 * 6550644022835692955399274413752913947494625692713179176042992953443318504023413877801570738254296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH2)) = N3.frac (6551086340887527073995384748357643850801580473038240988470580646334641452405459485160384074453949323) (19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6551086340887527073995384748357643850801580473038240988470580646334641452405459485160384074453949323 : Int) * 19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625 = (6551086340887527073995384748357643850801580473038240988470580646334641452405459485160384074453949323 : Int) * 19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH2)) = q11EdgeS005G026082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 1 4 q11EdgeS005G026082E0LogH2 q11EdgeS005G026082E0LogH1 q11EdgeS005G026082E0LogH2_exact hBridge32
theorem q11EdgeS005G026082E0LogH0_exact : hsum (q11EdgeS005G026082E0LogY ^ 2) 0 6 = q11EdgeS005G026082E0LogH0 := by
  have hBridge1 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge8 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082E0LogH0 = N3.frac (32361088349621879462741727790212092950897637794674202918730142754875552318292670597712446341498598644993754176597006041514724) (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875) := by simp only [q11EdgeS005G026082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082E0LogH1 = N3.frac (6551086340887527073995384748357643850801580473038240988470580646334641452405459485160384074453949323) (19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625) := by simp only [q11EdgeS005G026082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (555888044160839965689 : Int) * (6551086340887527073995384748357643850801580473038240988470580646334641452405459485160384074453949323 : Int) * (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 : Int) = (1213890191054920383818121368393813033246971912443210186237326899068580414053787047648021386515477345478276480840621592849 : Int) * 4939953132336846819679225 * 19651932068507078866197823241258741842483877078139537528128978860329955512070241633404712214762890625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH1) = N3.frac (1213890191054920383818121368393813033246971912443210186237326899068580414053787047648021386515477345478276480840621592849) (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 + (1213890191054920383818121368393813033246971912443210186237326899068580414053787047648021386515477345478276480840621592849 : Int) * 1) * (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 : Int) = (32361088349621879462741727790212092950897637794674202918730142754875552318292670597712446341498598644993754176597006041514724 : Int) * 1 * 32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH1)) = N3.frac (32361088349621879462741727790212092950897637794674202918730142754875552318292670597712446341498598644993754176597006041514724) (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (32361088349621879462741727790212092950897637794674202918730142754875552318292670597712446341498598644993754176597006041514724 : Int) * 32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 = (32361088349621879462741727790212092950897637794674202918730142754875552318292670597712446341498598644993754176597006041514724 : Int) * 32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082E0LogY ^ 2) * q11EdgeS005G026082E0LogH1)) = q11EdgeS005G026082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 0 5 q11EdgeS005G026082E0LogH1 q11EdgeS005G026082E0LogH0 q11EdgeS005G026082E0LogH1_exact hBridge32
theorem q11EdgeS005G026082E0LogP0_exact : (q11EdgeS005G026082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082E0LogP0 := by
  have hBridge1 : q11EdgeS005G026082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082E0LogP1_exact : (q11EdgeS005G026082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082E0LogP1 := by
  have hBridge1 : q11EdgeS005G026082E0LogP1 = N3.frac (555888044160839965689) (4939953132336846819679225) := by simp only [q11EdgeS005G026082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge10 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (555888044160839965689 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 1 * 4939953132336846819679225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E0LogP0 * (q11EdgeS005G026082E0LogY ^ 2)) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (555888044160839965689 : Int) * 4939953132336846819679225 = (555888044160839965689 : Int) * 4939953132336846819679225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E0LogP0 * (q11EdgeS005G026082E0LogY ^ 2)) = q11EdgeS005G026082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 0 q11EdgeS005G026082E0LogP0 q11EdgeS005G026082E0LogP1 q11EdgeS005G026082E0LogP0_exact hBridge19
theorem q11EdgeS005G026082E0LogP2_exact : (q11EdgeS005G026082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082E0LogP2 := by
  have hBridge1 : q11EdgeS005G026082E0LogP2 = N3.frac (309011517640963963873640139194838697244721) (24403136949684624427870719328093408322731896600625) := by simp only [q11EdgeS005G026082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E0LogP1 = N3.frac (555888044160839965689) (4939953132336846819679225) := by simp only [q11EdgeS005G026082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge10 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge9.trans hBridge8
  have hInt11 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24403136949684624427870719328093408322731896600625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (555888044160839965689 : Int) * (555888044160839965689 : Int) * (24403136949684624427870719328093408322731896600625 : Int) = (309011517640963963873640139194838697244721 : Int) * 4939953132336846819679225 * 4939953132336846819679225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E0LogP1 * (q11EdgeS005G026082E0LogY ^ 2)) = N3.frac (309011517640963963873640139194838697244721) (24403136949684624427870719328093408322731896600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24403136949684624427870719328093408322731896600625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24403136949684624427870719328093408322731896600625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (309011517640963963873640139194838697244721 : Int) * 24403136949684624427870719328093408322731896600625 = (309011517640963963873640139194838697244721 : Int) * 24403136949684624427870719328093408322731896600625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E0LogP1 * (q11EdgeS005G026082E0LogY ^ 2)) = q11EdgeS005G026082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 1 q11EdgeS005G026082E0LogP1 q11EdgeS005G026082E0LogP2 q11EdgeS005G026082E0LogP1_exact hBridge19
theorem q11EdgeS005G026082E0LogP3_exact : (q11EdgeS005G026082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082E0LogP3 := by
  have hBridge1 : q11EdgeS005G026082E0LogP3 = N3.frac (171775808164608354047082942307228333826507186166454384476377769) (120550352813439605926401517522295453808364870672562231935265017130434515625) := by simp only [q11EdgeS005G026082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E0LogP2 = N3.frac (309011517640963963873640139194838697244721) (24403136949684624427870719328093408322731896600625) := by simp only [q11EdgeS005G026082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge10 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge9.trans hBridge8
  have hInt11 : (24403136949684624427870719328093408322731896600625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (120550352813439605926401517522295453808364870672562231935265017130434515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (309011517640963963873640139194838697244721 : Int) * (555888044160839965689 : Int) * (120550352813439605926401517522295453808364870672562231935265017130434515625 : Int) = (171775808164608354047082942307228333826507186166454384476377769 : Int) * 24403136949684624427870719328093408322731896600625 * 4939953132336846819679225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E0LogP2 * (q11EdgeS005G026082E0LogY ^ 2)) = N3.frac (171775808164608354047082942307228333826507186166454384476377769) (120550352813439605926401517522295453808364870672562231935265017130434515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120550352813439605926401517522295453808364870672562231935265017130434515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (120550352813439605926401517522295453808364870672562231935265017130434515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (171775808164608354047082942307228333826507186166454384476377769 : Int) * 120550352813439605926401517522295453808364870672562231935265017130434515625 = (171775808164608354047082942307228333826507186166454384476377769 : Int) * 120550352813439605926401517522295453808364870672562231935265017130434515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E0LogP2 * (q11EdgeS005G026082E0LogY ^ 2)) = q11EdgeS005G026082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 2 q11EdgeS005G026082E0LogP2 q11EdgeS005G026082E0LogP3 q11EdgeS005G026082E0LogP2_exact hBridge19
theorem q11EdgeS005G026082E0LogP4_exact : (q11EdgeS005G026082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082E0LogP4 := by
  have hBridge1 : q11EdgeS005G026082E0LogP4 = N3.frac (95488118034771783048688274433985590283427886779358240103522060856458050596962367841) (595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625) := by simp only [q11EdgeS005G026082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E0LogP3 = N3.frac (171775808164608354047082942307228333826507186166454384476377769) (120550352813439605926401517522295453808364870672562231935265017130434515625) := by simp only [q11EdgeS005G026082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge10 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge9.trans hBridge8
  have hInt11 : (120550352813439605926401517522295453808364870672562231935265017130434515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (171775808164608354047082942307228333826507186166454384476377769 : Int) * (555888044160839965689 : Int) * (595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625 : Int) = (95488118034771783048688274433985590283427886779358240103522060856458050596962367841 : Int) * 120550352813439605926401517522295453808364870672562231935265017130434515625 * 4939953132336846819679225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E0LogP3 * (q11EdgeS005G026082E0LogY ^ 2)) = N3.frac (95488118034771783048688274433985590283427886779358240103522060856458050596962367841) (595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (95488118034771783048688274433985590283427886779358240103522060856458050596962367841 : Int) * 595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625 = (95488118034771783048688274433985590283427886779358240103522060856458050596962367841 : Int) * 595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E0LogP3 * (q11EdgeS005G026082E0LogY ^ 2)) = q11EdgeS005G026082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 3 q11EdgeS005G026082E0LogP3 q11EdgeS005G026082E0LogP4 q11EdgeS005G026082E0LogP3_exact hBridge19
theorem q11EdgeS005G026082E0LogP5_exact : (q11EdgeS005G026082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082E0LogP5 := by
  have hBridge1 : q11EdgeS005G026082E0LogP5 = N3.frac (53080703174948716093747557335339830783258991833537864761326991972035342590605725812825246215170637007449) (2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625) := by simp only [q11EdgeS005G026082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E0LogP4 = N3.frac (95488118034771783048688274433985590283427886779358240103522060856458050596962367841) (595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625) := by simp only [q11EdgeS005G026082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge10 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge9.trans hBridge8
  have hInt11 : (595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (95488118034771783048688274433985590283427886779358240103522060856458050596962367841 : Int) * (555888044160839965689 : Int) * (2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625 : Int) = (53080703174948716093747557335339830783258991833537864761326991972035342590605725812825246215170637007449 : Int) * 595513092985062995945388583068446722499511426610289016003908450313028954911219443436506430750390625 * 4939953132336846819679225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E0LogP4 * (q11EdgeS005G026082E0LogY ^ 2)) = N3.frac (53080703174948716093747557335339830783258991833537864761326991972035342590605725812825246215170637007449) (2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53080703174948716093747557335339830783258991833537864761326991972035342590605725812825246215170637007449 : Int) * 2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625 = (53080703174948716093747557335339830783258991833537864761326991972035342590605725812825246215170637007449 : Int) * 2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E0LogP4 * (q11EdgeS005G026082E0LogY ^ 2)) = q11EdgeS005G026082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 4 q11EdgeS005G026082E0LogP4 q11EdgeS005G026082E0LogP5 q11EdgeS005G026082E0LogP4_exact hBridge19
theorem q11EdgeS005G026082E0LogP6_exact : (q11EdgeS005G026082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082E0LogP6 := by
  have hBridge1 : q11EdgeS005G026082E0LogP6 = N3.frac (29506928270604330067071395137772869838640447566091779484217549779432584854453452647060121545831362769705860407314370797417361) (14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625) := by simp only [q11EdgeS005G026082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082E0LogP5 = N3.frac (53080703174948716093747557335339830783258991833537864761326991972035342590605725812825246215170637007449) (2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625) := by simp only [q11EdgeS005G026082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge10 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge9.trans hBridge8
  have hInt11 : (2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (53080703174948716093747557335339830783258991833537864761326991972035342590605725812825246215170637007449 : Int) * (555888044160839965689 : Int) * (14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625 : Int) = (29506928270604330067071395137772869838640447566091779484217549779432584854453452647060121545831362769705860407314370797417361 : Int) * 2941806769039165867487082697167609012533126438432887246231264129816043976170783346424072574555643924331661445465105947265625 * 4939953132336846819679225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082E0LogP5 * (q11EdgeS005G026082E0LogY ^ 2)) = N3.frac (29506928270604330067071395137772869838640447566091779484217549779432584854453452647060121545831362769705860407314370797417361) (14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (29506928270604330067071395137772869838640447566091779484217549779432584854453452647060121545831362769705860407314370797417361 : Int) * 14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625 = (29506928270604330067071395137772869838640447566091779484217549779432584854453452647060121545831362769705860407314370797417361 : Int) * 14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082E0LogP5 * (q11EdgeS005G026082E0LogY ^ 2)) = q11EdgeS005G026082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0LogY ^ 2) 5 q11EdgeS005G026082E0LogP5 q11EdgeS005G026082E0LogP6 q11EdgeS005G026082E0LogP5_exact hBridge19
def q11EdgeS005G026082E0LogPositive : QI := ⟨((-738795338641 : Rat) / 1099511627776), ((-738795338639 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082E0LogPositive_exact : logPos q11EdgeS005G026082E0LogArgument q11EdgeS005G026082E0LogK = q11EdgeS005G026082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082E0LogArgument q11EdgeS005G026082E0LogK q11EdgeS005G026082E0LogDown q11EdgeS005G026082E0LogUp q11EdgeS005G026082E0LogY q11EdgeS005G026082E0LogH0 q11EdgeS005G026082E0LogP6 q11EdgeS005G026082E0LogPositive
    q11EdgeS005G026082E0LogDown_exact q11EdgeS005G026082E0LogUp_exact q11EdgeS005G026082E0LogY_exact q11EdgeS005G026082E0LogH0_exact q11EdgeS005G026082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E0LogDown = N3.frac (1123088905909) (1099511627776) := by simp only [q11EdgeS005G026082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082E0LogUp = N3.frac (561544452955) (549755813888) := by simp only [q11EdgeS005G026082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082E0LogY = N3.frac (23577278133) (2222600533685) := by simp only [q11EdgeS005G026082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082E0LogH0 = N3.frac (32361088349621879462741727790212092950897637794674202918730142754875552318292670597712446341498598644993754176597006041514724) (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875) := by simp only [q11EdgeS005G026082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082E0LogP6 = N3.frac (29506928270604330067071395137772869838640447566091779484217549779432584854453452647060121545831362769705860407314370797417361) (14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625) := by simp only [q11EdgeS005G026082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1123088905909 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2222600533685 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2222600533685 ≤ (23577278133 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G026082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (23577278133 : Int) * (32361088349621879462741727790212092950897637794674202918730142754875552318292670597712446341498598644993754176597006041514724 : Int) * (71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375 : Int) = (762986380705620997475262326854805990563362318297726428334980970902495738810379238377617700949350760282754670269458010895873992362730292 : Int) * 2222600533685 * 32359874459430824542357909668843699137864390822761759708543905427976483737878616810664798320112083167648275900116165419921875 := by decide +kernel
  have hBridge21 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0) = N3.frac (762986380705620997475262326854805990563362318297726428334980970902495738810379238377617700949350760282754670269458010895873992362730292) (71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (762986380705620997475262326854805990563362318297726428334980970902495738810379238377617700949350760282754670269458010895873992362730292 : Int) * (71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375 : Int) = (1525972761411241994950524653709611981126724636595452856669961941804991477620758476755235401898701520565509340538916021791747984725460584 : Int) * 1 * 71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0)) = N3.frac (1525972761411241994950524653709611981126724636595452856669961941804991477620758476755235401898701520565509340538916021791747984725460584) (71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (32299692354229594402120140978082760784216916988772509465809208859799619687933620798441194170057483545807583790641481836662321168043751456880938974658809814453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (23577278133 : Int) * (29506928270604330067071395137772869838640447566091779484217549779432584854453452647060121545831362769705860407314370797417361 : Int) * (32299692354229594402120140978082760784216916988772509465809208859799619687933620798441194170057483545807583790641481836662321168043751456880938974658809814453125 : Int) = (695693054686518977985476827931614806367232662849348784704300455029454856036572376761881570458851946735776297423323587858602118379867013 : Int) * 2222600533685 * 14532387563444766312021970550993164436889208353979730528271718653427269924233362406172580955567180902518061653149351424300686713817944116328369140625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) = N3.frac (695693054686518977985476827931614806367232662849348784704300455029454856036572376761881570458851946735776297423323587858602118379867013) (32299692354229594402120140978082760784216916988772509465809208859799619687933620798441194170057483545807583790641481836662321168043751456880938974658809814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2222600533685 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (23577278133 : Int) * (23577278133 : Int) * (4939953132336846819679225 : Int) = (555888044160839965689 : Int) * 2222600533685 * 2222600533685 := by decide +kernel
  have hBridge36 : (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) = N3.frac (555888044160839965689) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G026082E0LogY ^ 2) = (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogY) := pow_two q11EdgeS005G026082E0LogY
  have hBridge38 : (q11EdgeS005G026082E0LogY ^ 2) = N3.frac (555888044160839965689) (4939953132336846819679225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 4939953132336846819679225 - (555888044160839965689 : Int) * 1) * (4939953132336846819679225 : Int) = (4939397244292685979713536 : Int) * 1 * 4939953132336846819679225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2)) = N3.frac (4939397244292685979713536) (4939953132336846819679225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32299692354229594402120140978082760784216916988772509465809208859799619687933620798441194170057483545807583790641481836662321168043751456880938974658809814453125 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4939953132336846819679225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (32296057701768570768941470492858189776310568451937322672679589120293442233739067674359354424005015751560339055945121797039262270862571474733562960281600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (4939397244292685979713536 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (695693054686518977985476827931614806367232662849348784704300455029454856036572376761881570458851946735776297423323587858602118379867013 : Int) * 4939953132336846819679225 * (32296057701768570768941470492858189776310568451937322672679589120293442233739067674359354424005015751560339055945121797039262270862571474733562960281600000000000 : Int) = (695693054686518977985476827931614806367232662849348784704300455029454856036572376761881570458851946735776297423323587858602118379867013 : Int) * 32299692354229594402120140978082760784216916988772509465809208859799619687933620798441194170057483545807583790641481836662321168043751456880938974658809814453125 * (4939397244292685979713536 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2))) = N3.frac (695693054686518977985476827931614806367232662849348784704300455029454856036572376761881570458851946735776297423323587858602118379867013) (32296057701768570768941470492858189776310568451937322672679589120293442233739067674359354424005015751560339055945121797039262270862571474733562960281600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (32296057701768570768941470492858189776310568451937322672679589120293442233739067674359354424005015751560339055945121797039262270862571474733562960281600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (16148028850884285384470735246429094888155284225968661336339794560146721116869533837179677212002507875780169527972560898519631135431285737366781480140800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (695693054686518977985476827931614806367232662849348784704300455029454856036572376761881570458851946735776297423323587858602118379867013 : Int) * (16148028850884285384470735246429094888155284225968661336339794560146721116869533837179677212002507875780169527972560898519631135431285737366781480140800000000000 : Int) = (695693054686518977985476827931614806367232662849348784704300455029454856036572376761881570458851946735776297423323587858602118379867013 : Int) * 1 * 32296057701768570768941470492858189776310568451937322672679589120293442233739067674359354424005015751560339055945121797039262270862571474733562960281600000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2)))) = N3.frac (695693054686518977985476827931614806367232662849348784704300455029454856036572376761881570458851946735776297423323587858602118379867013) (16148028850884285384470735246429094888155284225968661336339794560146721116869533837179677212002507875780169527972560898519631135431285737366781480140800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G026082E0LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G026082E0LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G026082E0LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G026082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((561544452955 : Int) * 1099511627776 - (1123088905909 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G026082E0LogUp - q11EdgeS005G026082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1123088905909 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1123088905909 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1123088905909 : Int) = (1 : Int) * 1099511627776 * (1123088905909 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G026082E0LogUp - q11EdgeS005G026082E0LogDown) / q11EdgeS005G026082E0LogDown) = N3.frac (1) (1123088905909) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (16148028850884285384470735246429094888155284225968661336339794560146721116869533837179677212002507875780169527972560898519631135431285737366781480140800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (177628317359727139229178087710720043769708126485655274699737740161613932285564872208976449332027586633581864807698169883715942489744143111034596281548800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((1525972761411241994950524653709611981126724636595452856669961941804991477620758476755235401898701520565509340538916021791747984725460584 : Int) * 16148028850884285384470735246429094888155284225968661336339794560146721116869533837179677212002507875780169527972560898519631135431285737366781480140800000000000 - (695693054686518977985476827931614806367232662849348784704300455029454856036572376761881570458851946735776297423323587858602118379867013 : Int) * 71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375) * (177628317359727139229178087710720043769708126485655274699737740161613932285564872208976449332027586633581864807698169883715942489744143111034596281548800000000000 : Int) = (3768692826290194546582743685412224012706429663985906752766197445209224072348495762243145921585053095358900478912162900595142023432314933838571387018206811095369 : Int) * 71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375 * 16148028850884285384470735246429094888155284225968661336339794560146721116869533837179677212002507875780169527972560898519631135431285737366781480140800000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2))))) = N3.frac (3768692826290194546582743685412224012706429663985906752766197445209224072348495762243145921585053095358900478912162900595142023432314933838571387018206811095369) (177628317359727139229178087710720043769708126485655274699737740161613932285564872208976449332027586633581864807698169883715942489744143111034596281548800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G026082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (177628317359727139229178087710720043769708126485655274699737740161613932285564872208976449332027586633581864807698169883715942489744143111034596281548800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3768692826290194546582743685412224012706429663985906752766197445209224072348495762243145921585053095358900478912162900595142023432314933838571387018206811095369 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 177628317359727139229178087710720043769708126485655274699737740161613932285564872208976449332027586633581864807698169883715942489744143111034596281548800000000000) * (1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000 : Int) = (-1165565181046990827197075540203126176101054744305010521269938355640768098616686999573921610579000970119250476821658829344174689826813176583308236464232129748663926369791 : Int) * 177628317359727139229178087710720043769708126485655274699737740161613932285564872208976449332027586633581864807698169883715942489744143111034596281548800000000000 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2))))) + ((q11EdgeS005G026082E0LogK : Rat) * L2.hi)) = N3.frac (-1165565181046990827197075540203126176101054744305010521269938355640768098616686999573921610579000970119250476821658829344174689826813176583308236464232129748663926369791) (1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (16148028850884285384470735246429094888155284225968661336339794560146721116869533837179677212002507875780169527972560898519631135431285737366781480140800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((1525972761411241994950524653709611981126724636595452856669961941804991477620758476755235401898701520565509340538916021791747984725460584 : Int) * 16148028850884285384470735246429094888155284225968661336339794560146721116869533837179677212002507875780169527972560898519631135431285737366781480140800000000000 + (695693054686518977985476827931614806367232662849348784704300455029454856036572376761881570458851946735776297423323587858602118379867013 : Int) * 71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375) * (35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000 : Int) = (753738565258038909316551798131885423224789068895224249658387504865561351604351851370631313918377179990237848061342599067594042102171649391500855252962233633931 : Int) * 71923074243510551509184285918253027320666969433827703373819414258474701085438737373133193345924007517432163341968313015814101506005859375 * 16148028850884285384470735246429094888155284225968661336339794560146721116869533837179677212002507875780169527972560898519631135431285737366781480140800000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2))))) = N3.frac (753738565258038909316551798131885423224789068895224249658387504865561351604351851370631313918377179990237848061342599067594042102171649391500855252962233633931) (35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1123088905909 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((753738565258038909316551798131885423224789068895224249658387504865561351604351851370631313918377179990237848061342599067594042102171649391500855252962233633931 : Int) * 1123088905909 + (1 : Int) * 35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000) * (35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000 : Int) = (753738565289671011891006352649683306274364501271058785453661398967510100081794404407977625990481117472251383005458238512307920494103829542174213445602233633931 : Int) * 35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000 * 1123088905909 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2))))) + ((q11EdgeS005G026082E0LogUp - q11EdgeS005G026082E0LogDown) / q11EdgeS005G026082E0LogDown)) = N3.frac (753738565289671011891006352649683306274364501271058785453661398967510100081794404407977625990481117472251383005458238512307920494103829542174213445602233633931) (35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G026082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((753738565289671011891006352649683306274364501271058785453661398967510100081794404407977625990481117472251383005458238512307920494103829542174213445602233633931 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000) * (1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000 : Int) = (-1165565181045446290936822450406291023191928075065946974216502636147467496050669284730578288892937323984374179112213947717221765570505536116940896398806851426541654921729 : Int) * 35525663471945427845835617542144008753941625297131054939947548032322786457112974441795289866405517326716372961539633976743188497948828622206919256309760000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2))))) + ((q11EdgeS005G026082E0LogUp - q11EdgeS005G026082E0LogDown) / q11EdgeS005G026082E0LogDown)) + ((q11EdgeS005G026082E0LogK : Rat) * L2.lo)) = N3.frac (-1165565181045446290936822450406291023191928075065946974216502636147467496050669284730578288892937323984374179112213947717221765570505536116940896398806851426541654921729) (1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-738795338641 : Int) * 1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000 ≤ (-1165565181046990827197075540203126176101054744305010521269938355640768098616686999573921610579000970119250476821658829344174689826813176583308236464232129748663926369791 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-1165565181046990827197075540203126176101054744305010521269938355640768098616686999573921610579000970119250476821658829344174689826813176583308236464232129748663926369791 : Int) * 1099511627776 < ((-738795338641 : Int)+1) * 1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2))))) + ((q11EdgeS005G026082E0LogK : Rat) * L2.hi))) = N3.frac (-738795338641) 1099511627776 := root129_rdn_cert (-738795338641 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-738795338639 : Int)-1) * 1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000 < (-1165565181045446290936822450406291023191928075065946974216502636147467496050669284730578288892937323984374179112213947717221765570505536116940896398806851426541654921729 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-1165565181045446290936822450406291023191928075065946974216502636147467496050669284730578288892937323984374179112213947717221765570505536116940896398806851426541654921729 : Int) * 1099511627776 ≤ (-738795338639 : Int) * 1734651536716085344034942262800000427438555922711477291989626368765761057476219455165785638008081900718572898512677440270663500876407647568697229312000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2))))) + ((q11EdgeS005G026082E0LogUp - q11EdgeS005G026082E0LogDown) / q11EdgeS005G026082E0LogDown)) + ((q11EdgeS005G026082E0LogK : Rat) * L2.lo))) = N3.frac (-738795338639) 1099511627776 := root129_rup_cert (-738795338639 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G026082E0LogPositive.lo = N3.frac (-738795338641) (1099511627776) := by simp only [q11EdgeS005G026082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G026082E0LogPositive.hi = N3.frac (-738795338639) (1099511627776) := by simp only [q11EdgeS005G026082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-738795338641 : Int) * 1099511627776 = (-738795338641 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2))))) + ((q11EdgeS005G026082E0LogK : Rat) * L2.hi))) = q11EdgeS005G026082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-738795338639 : Int) * 1099511627776 = (-738795338639 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G026082E0LogY * q11EdgeS005G026082E0LogP6) / ((1 : Rat) - (q11EdgeS005G026082E0LogY ^ 2))))) + ((q11EdgeS005G026082E0LogUp - q11EdgeS005G026082E0LogDown) / q11EdgeS005G026082E0LogDown)) + ((q11EdgeS005G026082E0LogK : Rat) * L2.lo))) = q11EdgeS005G026082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G026082E0LogValue : QI := ⟨((-738795338641 : Rat) / 1099511627776), ((-738795338639 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G026082E0LogValue_exact : logI q11EdgeS005G026082E0LogArgument = q11EdgeS005G026082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082E0LogArgument q11EdgeS005G026082E0LogK q11EdgeS005G026082E0LogPositive q11EdgeS005G026082E0LogValue q11EdgeS005G026082E0LogK_exact q11EdgeS005G026082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E0LogArgument = N3.frac (71254636086992009810834015657390331216029921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (71254636086992009810834015657390331216029921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082E0LogPositive.lo = N3.frac (-738795338641) (1099511627776) := by simp only [q11EdgeS005G026082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082E0LogPositive.hi = N3.frac (-738795338639) (1099511627776) := by simp only [q11EdgeS005G026082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082E0LogValue.lo = N3.frac (-738795338641) (1099511627776) := by simp only [q11EdgeS005G026082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082E0LogValue.hi = N3.frac (-738795338639) (1099511627776) := by simp only [q11EdgeS005G026082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-738795338641 : Int) * 1099511627776 = (-738795338641 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082E0LogPositive.lo = q11EdgeS005G026082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-738795338639 : Int) * 1099511627776 = (-738795338639 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082E0LogPositive.hi = q11EdgeS005G026082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082E0AtanMagnitude : Rat := ((1421624499227348399089 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082E0AtanReduced : Rat := ((1421624499227348399089 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082E0AtanRatio : Rat := ((-2634176246815606403644 : Rat) / 34704321474127348399089)
def q11EdgeS005G026082E0AtanDown : Rat := ((-2608021215 : Rat) / 34359738368)
def q11EdgeS005G026082E0AtanUp : Rat := ((-83456678879 : Rat) / 1099511627776)
def q11EdgeS005G026082E0AtanIndex : Nat := 1
theorem q11EdgeS005G026082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082E0AtanArgument = q11EdgeS005G026082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082E0AtanArgument = N3.frac (1421624499227348399089) (8320674243725000000000) := by simp only [q11EdgeS005G026082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8320674243725000000000 ≤ (1421624499227348399089 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G026082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082E0AtanMagnitude = N3.frac (1421624499227348399089) (8320674243725000000000) := by simp only [q11EdgeS005G026082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1421624499227348399089 : Int) * 8320674243725000000000 = (1421624499227348399089 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082E0AtanArgument = q11EdgeS005G026082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082E0AtanMagnitude = q11EdgeS005G026082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G026082E0AtanMagnitude = N3.frac (1421624499227348399089) (8320674243725000000000) := by simp only [q11EdgeS005G026082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1421624499227348399089 : Int) * 1 ≤ (1 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082E0AtanReduced = N3.frac (1421624499227348399089) (8320674243725000000000) := by simp only [q11EdgeS005G026082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1421624499227348399089 : Int) * 8320674243725000000000 = (1421624499227348399089 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082E0AtanMagnitude = q11EdgeS005G026082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082E0AtanIndex_exact : atIdx q11EdgeS005G026082E0AtanReduced = q11EdgeS005G026082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G026082E0AtanReduced = N3.frac (1421624499227348399089) (8320674243725000000000) := by simp only [q11EdgeS005G026082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 8320674243725000000000 ≤ (1421624499227348399089 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (1421624499227348399089 : Int) * 8 < (3 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G026082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G026082E0AtanIndex]
theorem q11EdgeS005G026082E0AtanRatio_exact : (q11EdgeS005G026082E0AtanReduced - (q11EdgeS005G026082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082E0AtanReduced * ((q11EdgeS005G026082E0AtanIndex : Rat) / 4)) = q11EdgeS005G026082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G026082E0AtanReduced = N3.frac (1421624499227348399089) (8320674243725000000000) := by simp only [q11EdgeS005G026082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G026082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G026082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G026082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1421624499227348399089 : Int) * 4 - (1 : Int) * 8320674243725000000000) * (8320674243725000000000 : Int) = (-658544061703901600911 : Int) * 8320674243725000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082E0AtanReduced - ((q11EdgeS005G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-658544061703901600911) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1421624499227348399089 : Int) * (1 : Int) * (33282696974900000000000 : Int) = (1421624499227348399089 : Int) * 8320674243725000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082E0AtanReduced * ((q11EdgeS005G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1421624499227348399089) (33282696974900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 33282696974900000000000 + (1421624499227348399089 : Int) * 1) * (33282696974900000000000 : Int) = (34704321474127348399089 : Int) * 1 * 33282696974900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082E0AtanReduced * ((q11EdgeS005G026082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34704321474127348399089) (33282696974900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (34704321474127348399089 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34704321474127348399089 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-658544061703901600911 : Int) * 33282696974900000000000 * (34704321474127348399089 : Int) = (-2634176246815606403644 : Int) * 8320674243725000000000 * (34704321474127348399089 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082E0AtanReduced - ((q11EdgeS005G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082E0AtanReduced * ((q11EdgeS005G026082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2634176246815606403644) (34704321474127348399089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082E0AtanRatio = N3.frac (-2634176246815606403644) (34704321474127348399089) := by simp only [q11EdgeS005G026082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (34704321474127348399089 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (34704321474127348399089 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-2634176246815606403644 : Int) * 34704321474127348399089 = (-2634176246815606403644 : Int) * 34704321474127348399089 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082E0AtanReduced - ((q11EdgeS005G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082E0AtanReduced * ((q11EdgeS005G026082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082E0AtanDown_exact : rdn q11EdgeS005G026082E0AtanRatio = q11EdgeS005G026082E0AtanDown := by
  have hBridge1 : q11EdgeS005G026082E0AtanRatio = N3.frac (-2634176246815606403644) (34704321474127348399089) := by simp only [q11EdgeS005G026082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (34704321474127348399089 : Nat) := by decide +kernel
  have hInt3 : (-83456678880 : Int) * 34704321474127348399089 ≤ (-2634176246815606403644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2634176246815606403644 : Int) * 1099511627776 < ((-83456678880 : Int)+1) * 34704321474127348399089 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082E0AtanRatio) = N3.frac (-83456678880) 1099511627776 := root129_rdn_cert (-83456678880 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-83456678880 : Int) * 34359738368 = (-2608021215 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082E0AtanRatio) = q11EdgeS005G026082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082E0AtanUp_exact : rup q11EdgeS005G026082E0AtanRatio = q11EdgeS005G026082E0AtanUp := by
  have hBridge1 : q11EdgeS005G026082E0AtanRatio = N3.frac (-2634176246815606403644) (34704321474127348399089) := by simp only [q11EdgeS005G026082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (34704321474127348399089 : Nat) := by decide +kernel
  have hInt3 : ((-83456678879 : Int)-1) * 34704321474127348399089 < (-2634176246815606403644 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-2634176246815606403644 : Int) * 1099511627776 ≤ (-83456678879 : Int) * 34704321474127348399089 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082E0AtanRatio) = N3.frac (-83456678879) 1099511627776 := root129_rup_cert (-83456678879 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082E0AtanUp = N3.frac (-83456678879) (1099511627776) := by simp only [q11EdgeS005G026082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-83456678879 : Int) * 1099511627776 = (-83456678879 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082E0AtanRatio) = q11EdgeS005G026082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082E0AtanH0 : Rat := ((176261412032060101289607775046192858613317498650368186863748654789462135724173857605355501415695125124777273 : Rat) / (77 * 2 ^ 350))
def q11EdgeS005G026082E0AtanH1 : Rat := ((149070536518000845154084739241303300357192051137134333273003937642100859839144376069397 : Rat) / (231 * 2 ^ 280))
def q11EdgeS005G026082E0AtanH2 : Rat := ((126184760419578852073927380346951961682055215651107794271990914973 : Rat) / (385 * 2 ^ 210))
def q11EdgeS005G026082E0AtanH3 : Rat := ((15263384050862868676234669302833938130552711 : Rat) / (77 * 2 ^ 140))
def q11EdgeS005G026082E0AtanH4 : Rat := ((12925291855970513651639 : Rat) / (99 * 2 ^ 70))
def q11EdgeS005G026082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082E0AtanP1 : Rat := ((6801774657890076225 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G026082E0AtanP2 : Rat := ((46264138496715663469798695336310250625 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G026082E0AtanP3 : Rat := ((314678244796077287269851303469747978845311543930103890625 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G026082E0AtanP4 : Rat := ((2140370510843288249783101682760337773190694865485337580600453425450312890625 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G026082E0AtanP5 : Rat := ((14558317899149114620313302344607119485030751389164673051815931018528261850386671313381337890625 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G026082E0AtanP6 : Rat := ((99022397747939942326459771940868158403224609683847932768913645524005282168052026953549772234137216105761962890625 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G026082E0AtanH6_exact : hsum (-q11EdgeS005G026082E0AtanDown ^ 2) 6 0 = q11EdgeS005G026082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge8 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (-6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082E0AtanH5_exact : hsum (-q11EdgeS005G026082E0AtanDown ^ 2) 5 1 = q11EdgeS005G026082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge8 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (-6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6801774657890076225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH6)) = q11EdgeS005G026082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E0AtanDown ^ 2) 5 0 q11EdgeS005G026082E0AtanH6 q11EdgeS005G026082E0AtanH5 q11EdgeS005G026082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e9afe47752f9f169 : q11EdgeS005G026082E0AtanH4 = N3.frac (12925291855970513651639) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanH4_exact : hsum (-q11EdgeS005G026082E0AtanDown ^ 2) 4 2 = q11EdgeS005G026082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge8 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (-6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E0AtanH4 = N3.frac (12925291855970513651639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e9afe47752f9f169
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6801774657890076225 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-6801774657890076225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH5) = N3.frac (-6801774657890076225) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-6801774657890076225 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12925291855970513651639 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH5)) = N3.frac (12925291855970513651639) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12925291855970513651639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12925291855970513651639 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH5)) = q11EdgeS005G026082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E0AtanDown ^ 2) 4 1 q11EdgeS005G026082E0AtanH5 q11EdgeS005G026082E0AtanH4 q11EdgeS005G026082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f36bab3ac9693a23 : q11EdgeS005G026082E0AtanH3 = N3.frac (15263384050862868676234669302833938130552711) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanH3_exact : hsum (-q11EdgeS005G026082E0AtanDown ^ 2) 3 3 = q11EdgeS005G026082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge8 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (-6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E0AtanH3 = N3.frac (15263384050862868676234669302833938130552711) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f36bab3ac9693a23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E0AtanH4 = N3.frac (12925291855970513651639) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_e9afe47752f9f169
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6801774657890076225 : Int) * (12925291855970513651639 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-9768324732419247653019572801687200686975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH4) = N3.frac (-9768324732419247653019572801687200686975) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-9768324732419247653019572801687200686975 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15263384050862868676234669302833938130552711 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH4)) = N3.frac (15263384050862868676234669302833938130552711) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15263384050862868676234669302833938130552711 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15263384050862868676234669302833938130552711 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH4)) = q11EdgeS005G026082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E0AtanDown ^ 2) 3 2 q11EdgeS005G026082E0AtanH4 q11EdgeS005G026082E0AtanH3 q11EdgeS005G026082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f05f0fe5323a2fde : q11EdgeS005G026082E0AtanH2 = N3.frac (126184760419578852073927380346951961682055215651107794271990914973) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanH2_exact : hsum (-q11EdgeS005G026082E0AtanDown ^ 2) 2 4 = q11EdgeS005G026082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge8 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (-6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E0AtanH2 = N3.frac (126184760419578852073927380346951961682055215651107794271990914973) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_f05f0fe5323a2fde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E0AtanH3 = N3.frac (15263384050862868676234669302833938130552711) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_f36bab3ac9693a23
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6801774657890076225 : Int) * (15263384050862868676234669302833938130552711 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-103818098830802634401049341992805440323089200535571041170395975 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH3) = N3.frac (-103818098830802634401049341992805440323089200535571041170395975) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-103818098830802634401049341992805440323089200535571041170395975 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126184760419578852073927380346951961682055215651107794271990914973 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH3)) = N3.frac (126184760419578852073927380346951961682055215651107794271990914973) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126184760419578852073927380346951961682055215651107794271990914973 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126184760419578852073927380346951961682055215651107794271990914973 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH3)) = q11EdgeS005G026082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E0AtanDown ^ 2) 2 3 q11EdgeS005G026082E0AtanH3 q11EdgeS005G026082E0AtanH2 q11EdgeS005G026082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_107b0561762f039e : q11EdgeS005G026082E0AtanH1 = N3.frac (149070536518000845154084739241303300357192051137134333273003937642100859839144376069397) (((231 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanH1_exact : hsum (-q11EdgeS005G026082E0AtanDown ^ 2) 1 5 = q11EdgeS005G026082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge8 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (-6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E0AtanH1 = N3.frac (149070536518000845154084739241303300357192051137134333273003937642100859839144376069397) (((231 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_107b0561762f039e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E0AtanH2 = N3.frac (126184760419578852073927380346951961682055215651107794271990914973) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_f05f0fe5323a2fde
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6801774657890076225 : Int) * (126184760419578852073927380346951961682055215651107794271990914973 : Int) * (((77 * 2 ^ 280 : Nat) : Int) : Int) = (-171656061126764435571275861369218484757758489960136621128539302598256707218892763385 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH2) = N3.frac (-171656061126764435571275861369218484757758489960136621128539302598256707218892763385) (((77 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 280 : Nat) : Int) + (-171656061126764435571275861369218484757758489960136621128539302598256707218892763385 : Int) * 3) * (((231 * 2 ^ 280 : Nat) : Int) : Int) = (149070536518000845154084739241303300357192051137134333273003937642100859839144376069397 : Int) * 3 * ((77 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH2)) = N3.frac (149070536518000845154084739241303300357192051137134333273003937642100859839144376069397) (((231 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (149070536518000845154084739241303300357192051137134333273003937642100859839144376069397 : Int) * ((231 * 2 ^ 280 : Nat) : Int) = (149070536518000845154084739241303300357192051137134333273003937642100859839144376069397 : Int) * ((231 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH2)) = q11EdgeS005G026082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E0AtanDown ^ 2) 1 4 q11EdgeS005G026082E0AtanH2 q11EdgeS005G026082E0AtanH1 q11EdgeS005G026082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2f8f81fe29cea80 : q11EdgeS005G026082E0AtanH0 = N3.frac (176261412032060101289607775046192858613317498650368186863748654789462135724173857605355501415695125124777273) (((77 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanH0_exact : hsum (-q11EdgeS005G026082E0AtanDown ^ 2) 0 6 = q11EdgeS005G026082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge8 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (-6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082E0AtanH0 = N3.frac (176261412032060101289607775046192858613317498650368186863748654789462135724173857605355501415695125124777273) (((77 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f2f8f81fe29cea80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082E0AtanH1 = N3.frac (149070536518000845154084739241303300357192051137134333273003937642100859839144376069397) (((231 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_107b0561762f039e
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6801774657890076225 : Int) * (149070536518000845154084739241303300357192051137134333273003937642100859839144376069397 : Int) * (((77 * 2 ^ 350 : Nat) : Int) : Int) = (-337981399175405104425433892067835828018005515589459664045685843330925734639472616035927173784552739928775 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((231 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH1) = N3.frac (-337981399175405104425433892067835828018005515589459664045685843330925734639472616035927173784552739928775) (((77 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 350 : Nat) : Int) + (-337981399175405104425433892067835828018005515589459664045685843330925734639472616035927173784552739928775 : Int) * 1) * (((77 * 2 ^ 350 : Nat) : Int) : Int) = (176261412032060101289607775046192858613317498650368186863748654789462135724173857605355501415695125124777273 : Int) * 1 * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH1)) = N3.frac (176261412032060101289607775046192858613317498650368186863748654789462135724173857605355501415695125124777273) (((77 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (176261412032060101289607775046192858613317498650368186863748654789462135724173857605355501415695125124777273 : Int) * ((77 * 2 ^ 350 : Nat) : Int) = (176261412032060101289607775046192858613317498650368186863748654789462135724173857605355501415695125124777273 : Int) * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082E0AtanDown ^ 2)) * q11EdgeS005G026082E0AtanH1)) = q11EdgeS005G026082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082E0AtanDown ^ 2) 0 5 q11EdgeS005G026082E0AtanH1 q11EdgeS005G026082E0AtanH0 q11EdgeS005G026082E0AtanH1_exact hBridge33
theorem q11EdgeS005G026082E0AtanP0_exact : (q11EdgeS005G026082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G026082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ce86493f97f119ea : q11EdgeS005G026082E0AtanP1 = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanP1_exact : (q11EdgeS005G026082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G026082E0AtanP1 = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ce86493f97f119ea
  have hBridge2 : q11EdgeS005G026082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge10 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6801774657890076225 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E0AtanP0 * (q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6801774657890076225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (6801774657890076225 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E0AtanP0 * (q11EdgeS005G026082E0AtanDown ^ 2)) = q11EdgeS005G026082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0AtanDown ^ 2) 0 q11EdgeS005G026082E0AtanP0 q11EdgeS005G026082E0AtanP1 q11EdgeS005G026082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8d75e09237bd207 : q11EdgeS005G026082E0AtanP2 = N3.frac (46264138496715663469798695336310250625) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanP2_exact : (q11EdgeS005G026082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G026082E0AtanP2 = N3.frac (46264138496715663469798695336310250625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_c8d75e09237bd207
  have hBridge2 : q11EdgeS005G026082E0AtanP1 = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_ce86493f97f119ea
  have hBridge3 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge10 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6801774657890076225 : Int) * (6801774657890076225 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (46264138496715663469798695336310250625 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E0AtanP1 * (q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (46264138496715663469798695336310250625) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46264138496715663469798695336310250625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (46264138496715663469798695336310250625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E0AtanP1 * (q11EdgeS005G026082E0AtanDown ^ 2)) = q11EdgeS005G026082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0AtanDown ^ 2) 1 q11EdgeS005G026082E0AtanP1 q11EdgeS005G026082E0AtanP2 q11EdgeS005G026082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8c6d23366b3dc65e : q11EdgeS005G026082E0AtanP3 = N3.frac (314678244796077287269851303469747978845311543930103890625) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanP3_exact : (q11EdgeS005G026082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G026082E0AtanP3 = N3.frac (314678244796077287269851303469747978845311543930103890625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_8c6d23366b3dc65e
  have hBridge2 : q11EdgeS005G026082E0AtanP2 = N3.frac (46264138496715663469798695336310250625) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_c8d75e09237bd207
  have hBridge3 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge10 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46264138496715663469798695336310250625 : Int) * (6801774657890076225 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (314678244796077287269851303469747978845311543930103890625 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E0AtanP2 * (q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (314678244796077287269851303469747978845311543930103890625) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314678244796077287269851303469747978845311543930103890625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (314678244796077287269851303469747978845311543930103890625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E0AtanP2 * (q11EdgeS005G026082E0AtanDown ^ 2)) = q11EdgeS005G026082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0AtanDown ^ 2) 2 q11EdgeS005G026082E0AtanP2 q11EdgeS005G026082E0AtanP3 q11EdgeS005G026082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6966f3e93eeff63 : q11EdgeS005G026082E0AtanP4 = N3.frac (2140370510843288249783101682760337773190694865485337580600453425450312890625) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanP4_exact : (q11EdgeS005G026082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G026082E0AtanP4 = N3.frac (2140370510843288249783101682760337773190694865485337580600453425450312890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c6966f3e93eeff63
  have hBridge2 : q11EdgeS005G026082E0AtanP3 = N3.frac (314678244796077287269851303469747978845311543930103890625) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_8c6d23366b3dc65e
  have hBridge3 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge10 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314678244796077287269851303469747978845311543930103890625 : Int) * (6801774657890076225 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (2140370510843288249783101682760337773190694865485337580600453425450312890625 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E0AtanP3 * (q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (2140370510843288249783101682760337773190694865485337580600453425450312890625) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2140370510843288249783101682760337773190694865485337580600453425450312890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (2140370510843288249783101682760337773190694865485337580600453425450312890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E0AtanP3 * (q11EdgeS005G026082E0AtanDown ^ 2)) = q11EdgeS005G026082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0AtanDown ^ 2) 3 q11EdgeS005G026082E0AtanP3 q11EdgeS005G026082E0AtanP4 q11EdgeS005G026082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_36b9a6110d473503 : q11EdgeS005G026082E0AtanP5 = N3.frac (14558317899149114620313302344607119485030751389164673051815931018528261850386671313381337890625) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanP5_exact : (q11EdgeS005G026082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G026082E0AtanP5 = N3.frac (14558317899149114620313302344607119485030751389164673051815931018528261850386671313381337890625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_36b9a6110d473503
  have hBridge2 : q11EdgeS005G026082E0AtanP4 = N3.frac (2140370510843288249783101682760337773190694865485337580600453425450312890625) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_c6966f3e93eeff63
  have hBridge3 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge10 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2140370510843288249783101682760337773190694865485337580600453425450312890625 : Int) * (6801774657890076225 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (14558317899149114620313302344607119485030751389164673051815931018528261850386671313381337890625 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E0AtanP4 * (q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (14558317899149114620313302344607119485030751389164673051815931018528261850386671313381337890625) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14558317899149114620313302344607119485030751389164673051815931018528261850386671313381337890625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (14558317899149114620313302344607119485030751389164673051815931018528261850386671313381337890625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E0AtanP4 * (q11EdgeS005G026082E0AtanDown ^ 2)) = q11EdgeS005G026082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0AtanDown ^ 2) 4 q11EdgeS005G026082E0AtanP4 q11EdgeS005G026082E0AtanP5 q11EdgeS005G026082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0d56d88f82ce8b7a : q11EdgeS005G026082E0AtanP6 = N3.frac (99022397747939942326459771940868158403224609683847932768913645524005282168052026953549772234137216105761962890625) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanP6_exact : (q11EdgeS005G026082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G026082E0AtanP6 = N3.frac (99022397747939942326459771940868158403224609683847932768913645524005282168052026953549772234137216105761962890625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_0d56d88f82ce8b7a
  have hBridge2 : q11EdgeS005G026082E0AtanP5 = N3.frac (14558317899149114620313302344607119485030751389164673051815931018528261850386671313381337890625) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_36b9a6110d473503
  have hBridge3 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-2608021215 : Int) * (-2608021215 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (6801774657890076225 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082E0AtanDown ^ 2) = (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanDown) := pow_two q11EdgeS005G026082E0AtanDown
  have hBridge10 : (q11EdgeS005G026082E0AtanDown ^ 2) = N3.frac (6801774657890076225) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14558317899149114620313302344607119485030751389164673051815931018528261850386671313381337890625 : Int) * (6801774657890076225 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (99022397747939942326459771940868158403224609683847932768913645524005282168052026953549772234137216105761962890625 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082E0AtanP5 * (q11EdgeS005G026082E0AtanDown ^ 2)) = N3.frac (99022397747939942326459771940868158403224609683847932768913645524005282168052026953549772234137216105761962890625) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99022397747939942326459771940868158403224609683847932768913645524005282168052026953549772234137216105761962890625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (99022397747939942326459771940868158403224609683847932768913645524005282168052026953549772234137216105761962890625 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082E0AtanP5 * (q11EdgeS005G026082E0AtanDown ^ 2)) = q11EdgeS005G026082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082E0AtanDown ^ 2) 5 q11EdgeS005G026082E0AtanP5 q11EdgeS005G026082E0AtanP6 q11EdgeS005G026082E0AtanP5_exact hBridge19
def q11EdgeS005G026082E0AtanSeries : QI := ⟨((-7055233854742802039195036919515343399875375129218684607656862264604096626760696080695812355822032309840401947796661200724280150786074509715 : Rat) / (1001 * 2 ^ 455)), ((-7055233854658062489138710580507643869622428101161625199530819142782462881965852457758865639208388600802848170417458004409962303853676953197 : Rat) / (1001 * 2 ^ 455))⟩
def q11EdgeS005G026082E0AtanShifted : QI := ⟨((7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273 : Rat) / (477313995361328125 * 2 ^ 455)), ((7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS005G026082E0AtanPositive : QI := ⟨((7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273 : Rat) / (477313995361328125 * 2 ^ 455)), ((7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS005G026082E0AtanValue : QI := ⟨((93029965883 : Rat) / 549755813888), ((23257491471 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_9aa9902222a4c931 : q11EdgeS005G026082E0AtanSeries.lo = N3.frac (-7055233854742802039195036919515343399875375129218684607656862264604096626760696080695812355822032309840401947796661200724280150786074509715) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ea22272843110f8 : q11EdgeS005G026082E0AtanSeries.hi = N3.frac (-7055233854658062489138710580507643869622428101161625199530819142782462881965852457758865639208388600802848170417458004409962303853676953197) (((1001 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanSeries_exact : atser q11EdgeS005G026082E0AtanRatio = q11EdgeS005G026082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082E0AtanRatio q11EdgeS005G026082E0AtanDown q11EdgeS005G026082E0AtanUp q11EdgeS005G026082E0AtanH0 q11EdgeS005G026082E0AtanP6 q11EdgeS005G026082E0AtanSeries
    q11EdgeS005G026082E0AtanDown_exact q11EdgeS005G026082E0AtanUp_exact q11EdgeS005G026082E0AtanH0_exact q11EdgeS005G026082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E0AtanDown = N3.frac (-2608021215) (34359738368) := by simp only [q11EdgeS005G026082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082E0AtanUp = N3.frac (-83456678879) (1099511627776) := by simp only [q11EdgeS005G026082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082E0AtanH0 = N3.frac (176261412032060101289607775046192858613317498650368186863748654789462135724173857605355501415695125124777273) (((77 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f2f8f81fe29cea80
  have hBridge7 : q11EdgeS005G026082E0AtanP6 = N3.frac (99022397747939942326459771940868158403224609683847932768913645524005282168052026953549772234137216105761962890625) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_0d56d88f82ce8b7a
  have hInt8 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-2608021215 : Int) * 1 < (0 : Int) * 34359738368 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-2608021215 : Int) * (176261412032060101289607775046192858613317498650368186863748654789462135724173857605355501415695125124777273 : Int) * (((77 * 2 ^ 385 : Nat) : Int) : Int) = (-459693501965469004318345936349418580245027518010894098901740806118628608407854808983156245309095420297498650133846695 : Int) * 34359738368 * ((77 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanH0) = N3.frac (-459693501965469004318345936349418580245027518010894098901740806118628608407854808983156245309095420297498650133846695) (((77 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G026082E0AtanDown) = N3.frac (2608021215) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-2608021215) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (2608021215 : Int) * (99022397747939942326459771940868158403224609683847932768913645524005282168052026953549772234137216105761962890625 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (258252514086795592133283541065845882633590306465569851495220480029595567666340881518609625545047806824866882958792724609375 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G026082E0AtanDown) * q11EdgeS005G026082E0AtanP6) = N3.frac (258252514086795592133283541065845882633590306465569851495220480029595567666340881518609625545047806824866882958792724609375) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (258252514086795592133283541065845882633590306465569851495220480029595567666340881518609625545047806824866882958792724609375 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (258252514086795592133283541065845882633590306465569851495220480029595567666340881518609625545047806824866882958792724609375 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G026082E0AtanDown) * q11EdgeS005G026082E0AtanP6) / (13 : Rat)) = N3.frac (258252514086795592133283541065845882633590306465569851495220480029595567666340881518609625545047806824866882958792724609375) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-459693501965469004318345936349418580245027518010894098901740806118628608407854808983156245309095420297498650133846695 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (258252514086795592133283541065845882633590306465569851495220480029595567666340881518609625545047806824866882958792724609375 : Int) * ((77 * 2 ^ 385 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (-7055233854742802039195036919515343399875375129218684607656862264604096626760696080695812355822032309840401947796661200724280150786074509715 : Int) * ((77 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanH0) - (((-q11EdgeS005G026082E0AtanDown) * q11EdgeS005G026082E0AtanP6) / (13 : Rat))) = N3.frac (-7055233854742802039195036919515343399875375129218684607656862264604096626760696080695812355822032309840401947796661200724280150786074509715) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-459693501965469004318345936349418580245027518010894098901740806118628608407854808983156245309095420297498650133846695 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (258252514086795592133283541065845882633590306465569851495220480029595567666340881518609625545047806824866882958792724609375 : Int) * ((77 * 2 ^ 385 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (-7055233854742762268307867552994154874210050988952759034749666566846966362806771522978391739326278443958068010434410171224304496706484665965 : Int) * ((77 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanH0) + (((-q11EdgeS005G026082E0AtanDown) * q11EdgeS005G026082E0AtanP6) / (13 : Rat))) = N3.frac (-7055233854742762268307867552994154874210050988952759034749666566846966362806771522978391739326278443958068010434410171224304496706484665965) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-83456678879 : Int) * 34359738368 - (-2608021215 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge44 : (q11EdgeS005G026082E0AtanUp - q11EdgeS005G026082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-7055233854742762268307867552994154874210050988952759034749666566846966362806771522978391739326278443958068010434410171224304496706484665965 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 455 : Nat) : Int)) * (((1001 * 2 ^ 455 : Nat) : Int) : Int) = (-7055233854658062489138710580507643869622428101161625199530819142782462881965852457758865639208388600802848170417458004409962303853676953197 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanH0) + (((-q11EdgeS005G026082E0AtanDown) * q11EdgeS005G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G026082E0AtanUp - q11EdgeS005G026082E0AtanDown)) = N3.frac (-7055233854658062489138710580507643869622428101161625199530819142782462881965852457758865639208388600802848170417458004409962303853676953197) (((1001 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G026082E0AtanSeries.lo = N3.frac (-7055233854742802039195036919515343399875375129218684607656862264604096626760696080695812355822032309840401947796661200724280150786074509715) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9aa9902222a4c931
  have hBridge53 : q11EdgeS005G026082E0AtanSeries.hi = N3.frac (-7055233854658062489138710580507643869622428101161625199530819142782462881965852457758865639208388600802848170417458004409962303853676953197) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3ea22272843110f8
  have hInt54 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-7055233854742802039195036919515343399875375129218684607656862264604096626760696080695812355822032309840401947796661200724280150786074509715 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (-7055233854742802039195036919515343399875375129218684607656862264604096626760696080695812355822032309840401947796661200724280150786074509715 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanH0) - (((-q11EdgeS005G026082E0AtanDown) * q11EdgeS005G026082E0AtanP6) / (13 : Rat))) = q11EdgeS005G026082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-7055233854658062489138710580507643869622428101161625199530819142782462881965852457758865639208388600802848170417458004409962303853676953197 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) = (-7055233854658062489138710580507643869622428101161625199530819142782462881965852457758865639208388600802848170417458004409962303853676953197 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G026082E0AtanDown * q11EdgeS005G026082E0AtanH0) + (((-q11EdgeS005G026082E0AtanDown) * q11EdgeS005G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G026082E0AtanUp - q11EdgeS005G026082E0AtanDown)) = q11EdgeS005G026082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_a3a1c9b376ec90bb : q11EdgeS005G026082E0AtanShifted.lo = N3.frac (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d45c41ec82d7f79 : q11EdgeS005G026082E0AtanShifted.hi = N3.frac (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanShifted_exact : atanS q11EdgeS005G026082E0AtanReduced = q11EdgeS005G026082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082E0AtanReduced q11EdgeS005G026082E0AtanRatio q11EdgeS005G026082E0AtanIndex q11EdgeS005G026082E0AtanSeries q11EdgeS005G026082E0AtanShifted
    q11EdgeS005G026082E0AtanIndex_exact q11EdgeS005G026082E0AtanRatio_exact q11EdgeS005G026082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082E0AtanSeries.lo = N3.frac (-7055233854742802039195036919515343399875375129218684607656862264604096626760696080695812355822032309840401947796661200724280150786074509715) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9aa9902222a4c931
  have hBridge9 : q11EdgeS005G026082E0AtanSeries.hi = N3.frac (-7055233854658062489138710580507643869622428101161625199530819142782462881965852457758865639208388600802848170417458004409962303853676953197) (((1001 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3ea22272843110f8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) + (-7055233854742802039195036919515343399875375129218684607656862264604096626760696080695812355822032309840401947796661200724280150786074509715 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G026082E0AtanSeries.lo) = N3.frac (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 455 : Nat) : Int) + (-7055233854658062489138710580507643869622428101161625199530819142782462881965852457758865639208388600802848170417458004409962303853676953197 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G026082E0AtanSeries.hi) = N3.frac (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082E0AtanShifted.lo = N3.frac (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a3a1c9b376ec90bb
  have hBridge21 : q11EdgeS005G026082E0AtanShifted.hi = N3.frac (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1d45c41ec82d7f79
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G026082E0AtanSeries.lo) = q11EdgeS005G026082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G026082E0AtanSeries.hi) = q11EdgeS005G026082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5b1fb38cdeeca000 : q11EdgeS005G026082E0AtanPositive.lo = N3.frac (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a68eaddcec1369c9 : q11EdgeS005G026082E0AtanPositive.hi = N3.frac (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082E0AtanPositive_exact : atanP q11EdgeS005G026082E0AtanMagnitude = q11EdgeS005G026082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082E0AtanMagnitude q11EdgeS005G026082E0AtanReduced q11EdgeS005G026082E0AtanShifted q11EdgeS005G026082E0AtanPositive
    q11EdgeS005G026082E0AtanReduced_exact q11EdgeS005G026082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E0AtanMagnitude = N3.frac (1421624499227348399089) (8320674243725000000000) := by simp only [q11EdgeS005G026082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1421624499227348399089 : Int) * 1 ≤ (1 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082E0AtanShifted.lo = N3.frac (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a3a1c9b376ec90bb
  have hBridge10 : q11EdgeS005G026082E0AtanShifted.hi = N3.frac (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_1d45c41ec82d7f79
  have hBridge11 : q11EdgeS005G026082E0AtanPositive.lo = N3.frac (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5b1fb38cdeeca000
  have hBridge12 : q11EdgeS005G026082E0AtanPositive.hi = N3.frac (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a68eaddcec1369c9
  have hInt13 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G026082E0AtanShifted.lo = q11EdgeS005G026082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G026082E0AtanShifted.hi = q11EdgeS005G026082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G026082E0AtanValue_exact : atanI q11EdgeS005G026082E0AtanArgument = q11EdgeS005G026082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082E0AtanArgument q11EdgeS005G026082E0AtanMagnitude q11EdgeS005G026082E0AtanPositive q11EdgeS005G026082E0AtanValue
    q11EdgeS005G026082E0AtanMagnitude_exact q11EdgeS005G026082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E0AtanArgument = N3.frac (1421624499227348399089) (8320674243725000000000) := by simp only [q11EdgeS005G026082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8320674243725000000000 ≤ (1421624499227348399089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G026082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082E0AtanPositive.lo = N3.frac (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5b1fb38cdeeca000
  have hBridge10 : q11EdgeS005G026082E0AtanPositive.hi = N3.frac (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_a68eaddcec1369c9
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (186059931766 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34527810646025644598917328648855755420070057046197215701285984411603804521126659589619522634895981867468419440275862885146447391089515829785195883788238848 rfl
  have hInt13 : (7514588896214709780222455389305966597687886049073043779628952584004870203132186271002036673452878698872701735201083980921815101005761516777627966648456273 : Int) * 1099511627776 < ((186059931766 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9879267175013326192090552924379873174167919153021862566644416551519970344688240388988707453267917615339398194481976721266402720619668170214804116211761151 rfl
  have hBridge14 : (rdn q11EdgeS005G026082E0AtanPositive.lo) = N3.frac (186059931766) 1099511627776 := root129_rdn_cert (186059931766 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((186059931768 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34548662142570094273150350380782806616279127316263369337214925052292006680958839475901118775001402505703145417602434800367948313537747819002932558525628415 rfl
  have hInt17 : (7514588896255116746547539657466211811004591061285419371899503236673786486572936953555414119641057050884110632253328831352616782366546477624784416383593391 : Int) * 1099511627776 ≤ (186059931768 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9858415678468876517857531192452821977958848882955708930715475910831768184856060502707111313162496977104672217155404806044901798171436180997067441474371584 rfl
  have hBridge18 : (rup q11EdgeS005G026082E0AtanPositive.hi) = N3.frac (186059931768) 1099511627776 := root129_rup_cert (186059931768 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G026082E0AtanValue.lo = N3.frac (93029965883) (549755813888) := by simp only [q11EdgeS005G026082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G026082E0AtanValue.hi = N3.frac (23257491471) (137438953472) := by simp only [q11EdgeS005G026082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (186059931766 : Int) * 549755813888 = (93029965883 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G026082E0AtanPositive.lo) = q11EdgeS005G026082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (186059931768 : Int) * 137438953472 = (23257491471 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G026082E0AtanPositive.hi) = q11EdgeS005G026082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G026082E0 : EV := ⟨⟨((-11431268943 : Rat) / 274877906944), ((-22862537885 : Rat) / 549755813888)⟩, ⟨((-738795338641 : Rat) / 2199023255552), ((-738795338639 : Rat) / 2199023255552)⟩, ⟨((93029965883 : Rat) / 549755813888), ((23257491471 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS005G026082E0AtU_exact : edge q11EdgeS005G026082E0U q11EdgeS005G026082Y = q11EdgeS005G026082E0 := by
  refine q11Edge082_exact q11EdgeS005G026082E0U q11EdgeS005G026082Y q11EdgeS005G026082E0LogArgument q11EdgeS005G026082E0AtanArgument q11EdgeS005G026082E0LogValue q11EdgeS005G026082E0AtanValue q11EdgeS005G026082E0
    q11EdgeS005G026082E0LogArgument_exact q11EdgeS005G026082E0AtanArgument_exact q11EdgeS005G026082E0LogValue_exact q11EdgeS005G026082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082E0U = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (11811754332707400805000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 11811754332707400805000 ≤ (1421624499227348399089 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G026082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082E0LogValue.lo = N3.frac (-738795338641) (1099511627776) := by simp only [q11EdgeS005G026082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082E0LogValue.hi = N3.frac (-738795338639) (1099511627776) := by simp only [q11EdgeS005G026082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-738795338641 : Int) * (2199023255552 : Int) = (-738795338641 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.lo) = N3.frac (-738795338641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-738795338639 : Int) * (2199023255552 : Int) = (-738795338639 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.hi) = N3.frac (-738795338639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082E0AtanValue.lo = N3.frac (93029965883) (549755813888) := by simp only [q11EdgeS005G026082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082E0AtanValue.hi = N3.frac (23257491471) (137438953472) := by simp only [q11EdgeS005G026082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-738795338641 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2937818594193 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.lo) - (1 : Rat)) = N3.frac (-2937818594193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1421624499227348399089 : Int) * (-2937818594193 : Int) * (25974322466490669872455205519360000 : Int) = (-4176474887790416288510675101890177 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.lo) - (1 : Rat))) = N3.frac (-4176474887790416288510675101890177) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (93029965883 : Int) * (20292439426945835837855629312 : Int) = (2418975128179042427606796875 : Int) * 2362350866541480161 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082E0AtanValue.lo) = N3.frac (2418975128179042427606796875) (20292439426945835837855629312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (20292439426945835837855629312 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-4176474887790416288510675101890177 : Int) * 20292439426945835837855629312 + (2418975128179042427606796875 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (-1080186723721241981173975101890177 : Int) * 25974322466490669872455205519360000 * 20292439426945835837855629312 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E0AtanValue.lo)) = N3.frac (-1080186723721241981173975101890177) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-738795338639 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2937818594191 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.hi) - (1 : Rat)) = N3.frac (-2937818594191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (1421624499227348399089 : Int) * (-2937818594191 : Int) * (25974322466490669872455205519360000 : Int) = (-4176474887787573039512220405091999 : Int) * 11811754332707400805000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.hi) - (1 : Rat))) = N3.frac (-4176474887787573039512220405091999) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (23257491471 : Int) * (5073109856736458959463907328 : Int) = (604743782051261133654609375 : Int) * 2362350866541480161 * 137438953472 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082E0AtanValue.hi) = N3.frac (604743782051261133654609375) (5073109856736458959463907328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (5073109856736458959463907328 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (25974322466490669872455205519360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4176474887787573039512220405091999 : Int) * 5073109856736458959463907328 + (604743782051261133654609375 : Int) * 25974322466490669872455205519360000) * (25974322466490669872455205519360000 : Int) = (-1080186723685116035200620405091999 : Int) * 25974322466490669872455205519360000 * 5073109856736458959463907328 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E0AtanValue.hi)) = N3.frac (-1080186723685116035200620405091999) (25974322466490669872455205519360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt79 : (-45725075772 : Int) * 25974322466490669872455205519360000 ≤ (-1080186723721241981173975101890177 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1080186723721241981173975101890177 : Int) * 1099511627776 < ((-45725075772 : Int)+1) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E0AtanValue.lo))) = N3.frac (-45725075772) 1099511627776 := root129_rdn_cert (-45725075772 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (25974322466490669872455205519360000 : Nat) := by decide +kernel
  have hInt83 : ((-45725075770 : Int)-1) * 25974322466490669872455205519360000 < (-1080186723685116035200620405091999 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1080186723685116035200620405091999 : Int) * 1099511627776 ≤ (-45725075770 : Int) * 25974322466490669872455205519360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E0AtanValue.hi))) = N3.frac (-45725075770) 1099511627776 := root129_rup_cert (-45725075770 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082E0.g.lo = N3.frac (-11431268943) (274877906944) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-45725075772 : Int) * 274877906944 = (-11431268943 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E0AtanValue.lo))) = q11EdgeS005G026082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082E0.g.hi = N3.frac (-22862537885) (549755813888) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-45725075770 : Int) * 549755813888 = (-22862537885 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082E0AtanValue.hi))) = q11EdgeS005G026082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082E0.l.lo = N3.frac (-738795338641) (2199023255552) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-738795338641 : Int) * 2199023255552 = (-738795338641 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.lo) = q11EdgeS005G026082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082E0.l.hi = N3.frac (-738795338639) (2199023255552) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-738795338639 : Int) * 2199023255552 = (-738795338639 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082E0LogValue.hi) = q11EdgeS005G026082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082E0.a.lo = N3.frac (93029965883) (549755813888) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (93029965883 : Int) * 549755813888 = (93029965883 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082E0AtanValue.lo = q11EdgeS005G026082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082E0.a.hi = N3.frac (23257491471) (137438953472) := by simp only [q11EdgeS005G026082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (23257491471 : Int) * 137438953472 = (23257491471 : Int) * 137438953472 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082E0AtanValue.hi = q11EdgeS005G026082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082E0_exact : edge (q11EdgeS005G026082X) q11EdgeS005G026082Y = q11EdgeS005G026082E0 := by
  rw [q11EdgeS005G026082E0U_exact]
  exact q11EdgeS005G026082E0AtU_exact

end Li2Lean.P0.Q11Data
end
