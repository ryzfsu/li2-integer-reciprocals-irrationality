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

def q11EdgeS005G026082F00U : Rat := ((7327501665581048801589 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082F00LogArgument : Rat := ((122925900529281645049392547001198013088924921 : Rat) / 139517540416232055270338490418914648025000000)
def q11EdgeS005G026082F00AtanArgument : Rat := ((7327501665581048801589 : Rat) / 8320674243725000000000)
theorem q11EdgeS005G026082F00U_exact : q11EdgeS005G026082X + frequencyEdge 0 = q11EdgeS005G026082F00U := by
  have hBridge1 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1421624499227348399089 : Int) * 2 + (1 : Int) * 11811754332707400805000) * (11811754332707400805000 : Int) = (7327501665581048801589 : Int) * 11811754332707400805000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082X + frequencyEdge 0) = N3.frac (7327501665581048801589) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082F00U = N3.frac (7327501665581048801589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7327501665581048801589 : Int) * 11811754332707400805000 = (7327501665581048801589 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G026082X + frequencyEdge 0) = q11EdgeS005G026082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G026082F00LogArgument_exact : q11EdgeS005G026082F00U ^ 2 + q11EdgeS005G026082Y ^ 2 = q11EdgeS005G026082F00LogArgument := by
  have hBridge1 : q11EdgeS005G026082F00U = N3.frac (7327501665581048801589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7327501665581048801589 : Int) * (7327501665581048801589 : Int) * (139517540416232055270338490418914648025000000 : Int) = (53692280659093044347516922001198013088924921 : Int) * 11811754332707400805000 * 11811754332707400805000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F00U * q11EdgeS005G026082F00U) = N3.frac (53692280659093044347516922001198013088924921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00U ^ 2) = (q11EdgeS005G026082F00U * q11EdgeS005G026082F00U) := pow_two q11EdgeS005G026082F00U
  have hBridge8 : (q11EdgeS005G026082F00U ^ 2) = N3.frac (53692280659093044347516922001198013088924921) (139517540416232055270338490418914648025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((53692280659093044347516922001198013088924921 : Int) * 5580701616649282210813539616756585921 + (2769344794807544028075025000000000000 : Int) * 139517540416232055270338490418914648025000000) * (139517540416232055270338490418914648025000000 : Int) = (122925900529281645049392547001198013088924921 : Int) * 139517540416232055270338490418914648025000000 * 5580701616649282210813539616756585921 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G026082F00U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = N3.frac (122925900529281645049392547001198013088924921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G026082F00LogArgument = N3.frac (122925900529281645049392547001198013088924921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (122925900529281645049392547001198013088924921 : Int) * 139517540416232055270338490418914648025000000 = (122925900529281645049392547001198013088924921 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G026082F00U ^ 2) + (q11EdgeS005G026082Y ^ 2)) = q11EdgeS005G026082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G026082F00AtanArgument_exact : q11EdgeS005G026082F00U / q11EdgeS005G026082Y = q11EdgeS005G026082F00AtanArgument := by
  have hBridge1 : q11EdgeS005G026082F00U = N3.frac (7327501665581048801589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1664134848745000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7327501665581048801589 : Int) * 2362350866541480161 * (8320674243725000000000 : Int) = (7327501665581048801589 : Int) * 11811754332707400805000 * (1664134848745000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F00U / q11EdgeS005G026082Y) = N3.frac (7327501665581048801589) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G026082F00AtanArgument = N3.frac (7327501665581048801589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7327501665581048801589 : Int) * 8320674243725000000000 = (7327501665581048801589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082F00U / q11EdgeS005G026082Y) = q11EdgeS005G026082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G026082F00LogK : Int := 0
def q11EdgeS005G026082F00LogDown : Rat := ((968756018659 : Rat) / 1099511627776)
def q11EdgeS005G026082F00LogUp : Rat := ((242189004665 : Rat) / 274877906944)
def q11EdgeS005G026082F00LogY : Rat := ((-130755609117 : Rat) / 2068267646435)
theorem q11EdgeS005G026082F00LogK_exact : logRed q11EdgeS005G026082F00LogArgument = q11EdgeS005G026082F00LogK := by
  have hBridge1 : q11EdgeS005G026082F00LogArgument = N3.frac (122925900529281645049392547001198013088924921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139517540416232055270338490418914648025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1674101755116753753278590213716932719646519 : Int) * 122925900529281645049392547001198013088924921 + (1475015006797205306907119581798083083347074 : Int) * 139517540416232055270338490418914648025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G026082F00LogArgument.num = (122925900529281645049392547001198013088924921 : Int) ∧ q11EdgeS005G026082F00LogArgument.den = (139517540416232055270338490418914648025000000 : Nat) := N3.canonical hInt2 (-1674101755116753753278590213716932719646519) (1475015006797205306907119581798083083347074) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 122925900529281645049392547001198013088924921 := by decide +kernel
  have hInt6 : (122925900529281645049392547001198013088924921 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 122925900529281645049392547001198013088924921 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 146 ≤ 139517540416232055270338490418914648025000000 := by decide +kernel
  have hInt9 : (139517540416232055270338490418914648025000000 : Nat) < 2 ^ (146 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 139517540416232055270338490418914648025000000 = 146 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (122925900529281645049392547001198013088924921 : Int) * 1 * (139517540416232055270338490418914648025000000 : Int) = (122925900529281645049392547001198013088924921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F00LogArgument / pow2z (0 : Int)) = N3.frac (122925900529281645049392547001198013088924921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (122925900529281645049392547001198013088924921 : Int) * 3 ≤ (4 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G026082F00LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 139517540416232055270338490418914648025000000 ≤ (122925900529281645049392547001198013088924921 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G026082F00LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 146 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G026082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G026082F00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 122925900529281645049392547001198013088924921 : Int) - (Nat.log2 139517540416232055270338490418914648025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G026082F00LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G026082F00LogDown_exact : rdn (q11EdgeS005G026082F00LogArgument / pow2z q11EdgeS005G026082F00LogK) = q11EdgeS005G026082F00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G026082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F00LogArgument = N3.frac (122925900529281645049392547001198013088924921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122925900529281645049392547001198013088924921 : Int) * 1 * (139517540416232055270338490418914648025000000 : Int) = (122925900529281645049392547001198013088924921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F00LogArgument / pow2z q11EdgeS005G026082F00LogK) = N3.frac (122925900529281645049392547001198013088924921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (139517540416232055270338490418914648025000000 : Nat) := by decide +kernel
  have hInt17 : (968756018659 : Int) * 139517540416232055270338490418914648025000000 ≤ (122925900529281645049392547001198013088924921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (122925900529281645049392547001198013088924921 : Int) * 1099511627776 < ((968756018659 : Int)+1) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G026082F00LogArgument / pow2z q11EdgeS005G026082F00LogK)) = N3.frac (968756018659) 1099511627776 := root129_rdn_cert (968756018659 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082F00LogDown = N3.frac (968756018659) (1099511627776) := by simp only [q11EdgeS005G026082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (968756018659 : Int) * 1099511627776 = (968756018659 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G026082F00LogArgument / pow2z q11EdgeS005G026082F00LogK)) = q11EdgeS005G026082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082F00LogUp_exact : rup (q11EdgeS005G026082F00LogArgument / pow2z q11EdgeS005G026082F00LogK) = q11EdgeS005G026082F00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G026082F00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS005G026082F00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F00LogArgument = N3.frac (122925900529281645049392547001198013088924921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (139517540416232055270338490418914648025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (122925900529281645049392547001198013088924921 : Int) * 1 * (139517540416232055270338490418914648025000000 : Int) = (122925900529281645049392547001198013088924921 : Int) * 139517540416232055270338490418914648025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F00LogArgument / pow2z q11EdgeS005G026082F00LogK) = N3.frac (122925900529281645049392547001198013088924921) (139517540416232055270338490418914648025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (139517540416232055270338490418914648025000000 : Nat) := by decide +kernel
  have hInt17 : ((968756018660 : Int)-1) * 139517540416232055270338490418914648025000000 < (122925900529281645049392547001198013088924921 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (122925900529281645049392547001198013088924921 : Int) * 1099511627776 ≤ (968756018660 : Int) * 139517540416232055270338490418914648025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G026082F00LogArgument / pow2z q11EdgeS005G026082F00LogK)) = N3.frac (968756018660) 1099511627776 := root129_rup_cert (968756018660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G026082F00LogUp = N3.frac (242189004665) (274877906944) := by simp only [q11EdgeS005G026082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (968756018660 : Int) * 274877906944 = (242189004665 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G026082F00LogArgument / pow2z q11EdgeS005G026082F00LogK)) = q11EdgeS005G026082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G026082F00LogY_exact : logCoordinate q11EdgeS005G026082F00LogDown = q11EdgeS005G026082F00LogY := by
  have hBridge1 : q11EdgeS005G026082F00LogDown = N3.frac (968756018659) (1099511627776) := by simp only [q11EdgeS005G026082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((968756018659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-130755609117 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G026082F00LogDown - (1 : Rat)) = N3.frac (-130755609117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((968756018659 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2068267646435 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G026082F00LogDown + (1 : Rat)) = N3.frac (2068267646435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-130755609117 : Int) * 1099511627776 * (2068267646435 : Int) = (-130755609117 : Int) * 1099511627776 * (2068267646435 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G026082F00LogDown - (1 : Rat)) / (q11EdgeS005G026082F00LogDown + (1 : Rat))) = N3.frac (-130755609117) (2068267646435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G026082F00LogDown = ((q11EdgeS005G026082F00LogDown - (1 : Rat)) / (q11EdgeS005G026082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G026082F00LogDown = N3.frac (-130755609117) (2068267646435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-130755609117 : Int) * 2068267646435 = (-130755609117 : Int) * 2068267646435 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G026082F00LogDown = q11EdgeS005G026082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G026082F00LogH0 : Rat := ((15777553550431711256075330016196068099627005601865272702528119181217280398263073598304560109046854641052999750691913566354724 : Rat) / 15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875)
def q11EdgeS005G026082F00LogH1 : Rat := ((3692238796432678128929065377928765853459550895691863714661290687844352804577286127504194538108501323 : Rat) / 11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625)
def q11EdgeS005G026082F00LogH2 : Rat := ((172705049032609542237208964982704361007824961430199817780632542491130016544 : Rat) / 861059406784581149718036286674747818194910861507418717337386893914710921875)
def q11EdgeS005G026082F00LogH3 : Rat := ((201916582473882158495235635173650813184098061558247 : Rat) / 1409021690884614665844666972164950863297539882748125)
def q11EdgeS005G026082F00LogH4 : Rat := ((47208914894027535091978676 : Rat) / 423495374671687642652713275)
def q11EdgeS005G026082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082F00LogP1 : Rat := ((17097029315557693519689 : Rat) / 4277731057289774168209225)
def q11EdgeS005G026082F00LogP2 : Rat := ((292308411417039174135127747427973105030656721 : Rat) / 18298982998501489166813856781362998224643375100625)
def q11EdgeS005G026082F00LogP3 : Rat := ((4997605479181217957489537718096585193697464470598553133981613679769 : Rat) / 78278127889507377247094207879522528926810078318856247030671535810428265625)
def q11EdgeS005G026082F00LogP4 : Rat := ((85444207385153037806304655028669714926439309361319401308711903907856703151917244542471841 : Rat) / 334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625)
def q11EdgeS005G026082F00LogP5 : Rat := ((1460842118508552663889356823742236808047589707239637929415257329550866927156846986717709216316364562455461577449 : Rat) / 1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625)
def q11EdgeS005G026082F00LogP6 : Rat := ((24976060525542131155518645518389983129960906785738146393241998133029366643039460501049456074784774324842882191666352748863636879893361 : Rat) / 6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625)
theorem q11EdgeS005G026082F00LogH6_exact : hsum (q11EdgeS005G026082F00LogY ^ 2) 6 0 = q11EdgeS005G026082F00LogH6 := by
  have hBridge1 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge8 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G026082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G026082F00LogH5_exact : hsum (q11EdgeS005G026082F00LogY ^ 2) 5 1 = q11EdgeS005G026082F00LogH5 := by
  have hBridge1 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge8 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17097029315557693519689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4277731057289774168209225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH6)) = q11EdgeS005G026082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 5 0 q11EdgeS005G026082F00LogH6 q11EdgeS005G026082F00LogH5 q11EdgeS005G026082F00LogH6_exact hBridge32
theorem q11EdgeS005G026082F00LogH4_exact : hsum (q11EdgeS005G026082F00LogY ^ 2) 4 2 = q11EdgeS005G026082F00LogH4 := by
  have hBridge1 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge8 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F00LogH4 = N3.frac (47208914894027535091978676) (423495374671687642652713275) := by simp only [q11EdgeS005G026082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47055041630187515850301475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17097029315557693519689 : Int) * (1 : Int) * (47055041630187515850301475 : Int) = (17097029315557693519689 : Int) * 4277731057289774168209225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH5) = N3.frac (17097029315557693519689) (47055041630187515850301475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47055041630187515850301475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (423495374671687642652713275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47055041630187515850301475 + (17097029315557693519689 : Int) * 9) * (423495374671687642652713275 : Int) = (47208914894027535091978676 : Int) * 9 * 47055041630187515850301475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH5)) = N3.frac (47208914894027535091978676) (423495374671687642652713275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (423495374671687642652713275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (423495374671687642652713275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47208914894027535091978676 : Int) * 423495374671687642652713275 = (47208914894027535091978676 : Int) * 423495374671687642652713275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH5)) = q11EdgeS005G026082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 4 1 q11EdgeS005G026082F00LogH5 q11EdgeS005G026082F00LogH4 q11EdgeS005G026082F00LogH5_exact hBridge32
theorem q11EdgeS005G026082F00LogH3_exact : hsum (q11EdgeS005G026082F00LogY ^ 2) 3 3 = q11EdgeS005G026082F00LogH3 := by
  have hBridge1 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge8 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F00LogH3 = N3.frac (201916582473882158495235635173650813184098061558247) (1409021690884614665844666972164950863297539882748125) := by simp only [q11EdgeS005G026082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F00LogH4 = N3.frac (47208914894027535091978676) (423495374671687642652713275) := by simp only [q11EdgeS005G026082F00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (423495374671687642652713275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (201288812983516380834952424594992980471077126106875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17097029315557693519689 : Int) * (47208914894027535091978676 : Int) * (201288812983516380834952424594992980471077126106875 : Int) = (89681355766539665754744368379690387574419350196 : Int) * 4277731057289774168209225 * 423495374671687642652713275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH4) = N3.frac (89681355766539665754744368379690387574419350196) (201288812983516380834952424594992980471077126106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (201288812983516380834952424594992980471077126106875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1409021690884614665844666972164950863297539882748125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 201288812983516380834952424594992980471077126106875 + (89681355766539665754744368379690387574419350196 : Int) * 7) * (1409021690884614665844666972164950863297539882748125 : Int) = (201916582473882158495235635173650813184098061558247 : Int) * 7 * 201288812983516380834952424594992980471077126106875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH4)) = N3.frac (201916582473882158495235635173650813184098061558247) (1409021690884614665844666972164950863297539882748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1409021690884614665844666972164950863297539882748125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1409021690884614665844666972164950863297539882748125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (201916582473882158495235635173650813184098061558247 : Int) * 1409021690884614665844666972164950863297539882748125 = (201916582473882158495235635173650813184098061558247 : Int) * 1409021690884614665844666972164950863297539882748125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH4)) = q11EdgeS005G026082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 3 2 q11EdgeS005G026082F00LogH4 q11EdgeS005G026082F00LogH3 q11EdgeS005G026082F00LogH4_exact hBridge32
theorem q11EdgeS005G026082F00LogH2_exact : hsum (q11EdgeS005G026082F00LogY ^ 2) 2 4 = q11EdgeS005G026082F00LogH2 := by
  have hBridge1 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge8 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F00LogH2 = N3.frac (172705049032609542237208964982704361007824961430199817780632542491130016544) (861059406784581149718036286674747818194910861507418717337386893914710921875) := by simp only [q11EdgeS005G026082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F00LogH3 = N3.frac (201916582473882158495235635173650813184098061558247) (1409021690884614665844666972164950863297539882748125) := by simp only [q11EdgeS005G026082F00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1409021690884614665844666972164950863297539882748125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (861059406784581149718036286674747818194910861507418717337386893914710921875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17097029315557693519689 : Int) * (201916582473882158495235635173650813184098061558247 : Int) * (861059406784581149718036286674747818194910861507418717337386893914710921875 : Int) = (493167675693312293601707647754797368842789128716074313155163708187832169 : Int) * 4277731057289774168209225 * 1409021690884614665844666972164950863297539882748125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH3) = N3.frac (493167675693312293601707647754797368842789128716074313155163708187832169) (861059406784581149718036286674747818194910861507418717337386893914710921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (861059406784581149718036286674747818194910861507418717337386893914710921875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (861059406784581149718036286674747818194910861507418717337386893914710921875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 861059406784581149718036286674747818194910861507418717337386893914710921875 + (493167675693312293601707647754797368842789128716074313155163708187832169 : Int) * 5) * (861059406784581149718036286674747818194910861507418717337386893914710921875 : Int) = (172705049032609542237208964982704361007824961430199817780632542491130016544 : Int) * 5 * 861059406784581149718036286674747818194910861507418717337386893914710921875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH3)) = N3.frac (172705049032609542237208964982704361007824961430199817780632542491130016544) (861059406784581149718036286674747818194910861507418717337386893914710921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (861059406784581149718036286674747818194910861507418717337386893914710921875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (861059406784581149718036286674747818194910861507418717337386893914710921875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (172705049032609542237208964982704361007824961430199817780632542491130016544 : Int) * 861059406784581149718036286674747818194910861507418717337386893914710921875 = (172705049032609542237208964982704361007824961430199817780632542491130016544 : Int) * 861059406784581149718036286674747818194910861507418717337386893914710921875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH3)) = q11EdgeS005G026082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 2 3 q11EdgeS005G026082F00LogH3 q11EdgeS005G026082F00LogH2 q11EdgeS005G026082F00LogH3_exact hBridge32
theorem q11EdgeS005G026082F00LogH1_exact : hsum (q11EdgeS005G026082F00LogY ^ 2) 1 5 = q11EdgeS005G026082F00LogH1 := by
  have hBridge1 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge8 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F00LogH1 = N3.frac (3692238796432678128929065377928765853459550895691863714661290687844352804577286127504194538108501323) (11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625) := by simp only [q11EdgeS005G026082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F00LogH2 = N3.frac (172705049032609542237208964982704361007824961430199817780632542491130016544) (861059406784581149718036286674747818194910861507418717337386893914710921875) := by simp only [q11EdgeS005G026082F00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (861059406784581149718036286674747818194910861507418717337386893914710921875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3683380566573912066265341328834055390150100549323680552046549972966681363294942565101146517629296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17097029315557693519689 : Int) * (172705049032609542237208964982704361007824961430199817780632542491130016544 : Int) * (3683380566573912066265341328834055390150100549323680552046549972966681363294942565101146517629296875 : Int) = (2952743286255354221241349698236821103150115456061054204913571625890480427447854134349340159734816 : Int) * 4277731057289774168209225 * 861059406784581149718036286674747818194910861507418717337386893914710921875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH2) = N3.frac (2952743286255354221241349698236821103150115456061054204913571625890480427447854134349340159734816) (3683380566573912066265341328834055390150100549323680552046549972966681363294942565101146517629296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3683380566573912066265341328834055390150100549323680552046549972966681363294942565101146517629296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3683380566573912066265341328834055390150100549323680552046549972966681363294942565101146517629296875 + (2952743286255354221241349698236821103150115456061054204913571625890480427447854134349340159734816 : Int) * 3) * (11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625 : Int) = (3692238796432678128929065377928765853459550895691863714661290687844352804577286127504194538108501323 : Int) * 3 * 3683380566573912066265341328834055390150100549323680552046549972966681363294942565101146517629296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH2)) = N3.frac (3692238796432678128929065377928765853459550895691863714661290687844352804577286127504194538108501323) (11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3692238796432678128929065377928765853459550895691863714661290687844352804577286127504194538108501323 : Int) * 11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625 = (3692238796432678128929065377928765853459550895691863714661290687844352804577286127504194538108501323 : Int) * 11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH2)) = q11EdgeS005G026082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 1 4 q11EdgeS005G026082F00LogH2 q11EdgeS005G026082F00LogH1 q11EdgeS005G026082F00LogH2_exact hBridge32
theorem q11EdgeS005G026082F00LogH0_exact : hsum (q11EdgeS005G026082F00LogY ^ 2) 0 6 = q11EdgeS005G026082F00LogH0 := by
  have hBridge1 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge6 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge8 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G026082F00LogH0 = N3.frac (15777553550431711256075330016196068099627005601865272702528119181217280398263073598304560109046854641052999750691913566354724) (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875) := by simp only [q11EdgeS005G026082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G026082F00LogH1 = N3.frac (3692238796432678128929065377928765853459550895691863714661290687844352804577286127504194538108501323) (11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625) := by simp only [q11EdgeS005G026082F00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (17097029315557693519689 : Int) * (3692238796432678128929065377928765853459550895691863714661290687844352804577286127504194538108501323 : Int) * (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 : Int) = (21042104980882984348058132588352855060399740078638038690920170055880325084415934676289675631258459617038661162798927682849 : Int) * 4277731057289774168209225 * 11050141699721736198796023986502166170450301647971041656139649918900044089884827695303439552887890625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH1) = N3.frac (21042104980882984348058132588352855060399740078638038690920170055880325084415934676289675631258459617038661162798927682849) (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 + (21042104980882984348058132588352855060399740078638038690920170055880325084415934676289675631258459617038661162798927682849 : Int) * 1) * (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 : Int) = (15777553550431711256075330016196068099627005601865272702528119181217280398263073598304560109046854641052999750691913566354724 : Int) * 1 * 15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH1)) = N3.frac (15777553550431711256075330016196068099627005601865272702528119181217280398263073598304560109046854641052999750691913566354724) (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15777553550431711256075330016196068099627005601865272702528119181217280398263073598304560109046854641052999750691913566354724 : Int) * 15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 = (15777553550431711256075330016196068099627005601865272702528119181217280398263073598304560109046854641052999750691913566354724 : Int) * 15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G026082F00LogY ^ 2) * q11EdgeS005G026082F00LogH1)) = q11EdgeS005G026082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 0 5 q11EdgeS005G026082F00LogH1 q11EdgeS005G026082F00LogH0 q11EdgeS005G026082F00LogH1_exact hBridge32
theorem q11EdgeS005G026082F00LogP0_exact : (q11EdgeS005G026082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G026082F00LogP0 := by
  have hBridge1 : q11EdgeS005G026082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G026082F00LogP1_exact : (q11EdgeS005G026082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G026082F00LogP1 := by
  have hBridge1 : q11EdgeS005G026082F00LogP1 = N3.frac (17097029315557693519689) (4277731057289774168209225) := by simp only [q11EdgeS005G026082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge10 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (17097029315557693519689 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 1 * 4277731057289774168209225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F00LogP0 * (q11EdgeS005G026082F00LogY ^ 2)) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (17097029315557693519689 : Int) * 4277731057289774168209225 = (17097029315557693519689 : Int) * 4277731057289774168209225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F00LogP0 * (q11EdgeS005G026082F00LogY ^ 2)) = q11EdgeS005G026082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 0 q11EdgeS005G026082F00LogP0 q11EdgeS005G026082F00LogP1 q11EdgeS005G026082F00LogP0_exact hBridge19
theorem q11EdgeS005G026082F00LogP2_exact : (q11EdgeS005G026082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G026082F00LogP2 := by
  have hBridge1 : q11EdgeS005G026082F00LogP2 = N3.frac (292308411417039174135127747427973105030656721) (18298982998501489166813856781362998224643375100625) := by simp only [q11EdgeS005G026082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F00LogP1 = N3.frac (17097029315557693519689) (4277731057289774168209225) := by simp only [q11EdgeS005G026082F00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge10 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge9.trans hBridge8
  have hInt11 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18298982998501489166813856781362998224643375100625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17097029315557693519689 : Int) * (17097029315557693519689 : Int) * (18298982998501489166813856781362998224643375100625 : Int) = (292308411417039174135127747427973105030656721 : Int) * 4277731057289774168209225 * 4277731057289774168209225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F00LogP1 * (q11EdgeS005G026082F00LogY ^ 2)) = N3.frac (292308411417039174135127747427973105030656721) (18298982998501489166813856781362998224643375100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18298982998501489166813856781362998224643375100625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18298982998501489166813856781362998224643375100625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (292308411417039174135127747427973105030656721 : Int) * 18298982998501489166813856781362998224643375100625 = (292308411417039174135127747427973105030656721 : Int) * 18298982998501489166813856781362998224643375100625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F00LogP1 * (q11EdgeS005G026082F00LogY ^ 2)) = q11EdgeS005G026082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 1 q11EdgeS005G026082F00LogP1 q11EdgeS005G026082F00LogP2 q11EdgeS005G026082F00LogP1_exact hBridge19
theorem q11EdgeS005G026082F00LogP3_exact : (q11EdgeS005G026082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G026082F00LogP3 := by
  have hBridge1 : q11EdgeS005G026082F00LogP3 = N3.frac (4997605479181217957489537718096585193697464470598553133981613679769) (78278127889507377247094207879522528926810078318856247030671535810428265625) := by simp only [q11EdgeS005G026082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F00LogP2 = N3.frac (292308411417039174135127747427973105030656721) (18298982998501489166813856781362998224643375100625) := by simp only [q11EdgeS005G026082F00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge10 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge9.trans hBridge8
  have hInt11 : (18298982998501489166813856781362998224643375100625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (78278127889507377247094207879522528926810078318856247030671535810428265625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (292308411417039174135127747427973105030656721 : Int) * (17097029315557693519689 : Int) * (78278127889507377247094207879522528926810078318856247030671535810428265625 : Int) = (4997605479181217957489537718096585193697464470598553133981613679769 : Int) * 18298982998501489166813856781362998224643375100625 * 4277731057289774168209225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F00LogP2 * (q11EdgeS005G026082F00LogY ^ 2)) = N3.frac (4997605479181217957489537718096585193697464470598553133981613679769) (78278127889507377247094207879522528926810078318856247030671535810428265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78278127889507377247094207879522528926810078318856247030671535810428265625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (78278127889507377247094207879522528926810078318856247030671535810428265625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4997605479181217957489537718096585193697464470598553133981613679769 : Int) * 78278127889507377247094207879522528926810078318856247030671535810428265625 = (4997605479181217957489537718096585193697464470598553133981613679769 : Int) * 78278127889507377247094207879522528926810078318856247030671535810428265625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F00LogP2 * (q11EdgeS005G026082F00LogY ^ 2)) = q11EdgeS005G026082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 2 q11EdgeS005G026082F00LogP2 q11EdgeS005G026082F00LogP3 q11EdgeS005G026082F00LogP2_exact hBridge19
theorem q11EdgeS005G026082F00LogP4_exact : (q11EdgeS005G026082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G026082F00LogP4 := by
  have hBridge1 : q11EdgeS005G026082F00LogP4 = N3.frac (85444207385153037806304655028669714926439309361319401308711903907856703151917244542471841) (334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625) := by simp only [q11EdgeS005G026082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F00LogP3 = N3.frac (4997605479181217957489537718096585193697464470598553133981613679769) (78278127889507377247094207879522528926810078318856247030671535810428265625) := by simp only [q11EdgeS005G026082F00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge10 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge9.trans hBridge8
  have hInt11 : (78278127889507377247094207879522528926810078318856247030671535810428265625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4997605479181217957489537718096585193697464470598553133981613679769 : Int) * (17097029315557693519689 : Int) * (334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625 : Int) = (85444207385153037806304655028669714926439309361319401308711903907856703151917244542471841 : Int) * 78278127889507377247094207879522528926810078318856247030671535810428265625 * 4277731057289774168209225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F00LogP3 * (q11EdgeS005G026082F00LogY ^ 2)) = N3.frac (85444207385153037806304655028669714926439309361319401308711903907856703151917244542471841) (334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (85444207385153037806304655028669714926439309361319401308711903907856703151917244542471841 : Int) * 334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625 = (85444207385153037806304655028669714926439309361319401308711903907856703151917244542471841 : Int) * 334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F00LogP3 * (q11EdgeS005G026082F00LogY ^ 2)) = q11EdgeS005G026082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 3 q11EdgeS005G026082F00LogP3 q11EdgeS005G026082F00LogP4 q11EdgeS005G026082F00LogP3_exact hBridge19
theorem q11EdgeS005G026082F00LogP5_exact : (q11EdgeS005G026082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G026082F00LogP5 := by
  have hBridge1 : q11EdgeS005G026082F00LogP5 = N3.frac (1460842118508552663889356823742236808047589707239637929415257329550866927156846986717709216316364562455461577449) (1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625) := by simp only [q11EdgeS005G026082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F00LogP4 = N3.frac (85444207385153037806304655028669714926439309361319401308711903907856703151917244542471841) (334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625) := by simp only [q11EdgeS005G026082F00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge10 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge9.trans hBridge8
  have hInt11 : (334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (85444207385153037806304655028669714926439309361319401308711903907856703151917244542471841 : Int) * (17097029315557693519689 : Int) * (1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625 : Int) = (1460842118508552663889356823742236808047589707239637929415257329550866927156846986717709216316364562455461577449 : Int) * 334852778779446551478667393530368671831827322665789141095140906633334669390449324100104228875390625 * 4277731057289774168209225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F00LogP4 * (q11EdgeS005G026082F00LogY ^ 2)) = N3.frac (1460842118508552663889356823742236808047589707239637929415257329550866927156846986717709216316364562455461577449) (1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1460842118508552663889356823742236808047589707239637929415257329550866927156846986717709216316364562455461577449 : Int) * 1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625 = (1460842118508552663889356823742236808047589707239637929415257329550866927156846986717709216316364562455461577449 : Int) * 1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F00LogP4 * (q11EdgeS005G026082F00LogY ^ 2)) = q11EdgeS005G026082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 4 q11EdgeS005G026082F00LogP4 q11EdgeS005G026082F00LogP5 q11EdgeS005G026082F00LogP4_exact hBridge19
theorem q11EdgeS005G026082F00LogP6_exact : (q11EdgeS005G026082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G026082F00LogP6 := by
  have hBridge1 : q11EdgeS005G026082F00LogP6 = N3.frac (24976060525542131155518645518389983129960906785738146393241998133029366643039460501049456074784774324842882191666352748863636879893361) (6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625) := by simp only [q11EdgeS005G026082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G026082F00LogP5 = N3.frac (1460842118508552663889356823742236808047589707239637929415257329550866927156846986717709216316364562455461577449) (1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625) := by simp only [q11EdgeS005G026082F00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge8 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge10 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge9.trans hBridge8
  have hInt11 : (1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1460842118508552663889356823742236808047589707239637929415257329550866927156846986717709216316364562455461577449 : Int) * (17097029315557693519689 : Int) * (6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625 : Int) = (24976060525542131155518645518389983129960906785738146393241998133029366643039460501049456074784774324842882191666352748863636879893361 : Int) * 1432410131404620751975206534873428658596964169253330423985199910105581824834423423966206403037781471039632826320828603515625 * 4277731057289774168209225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G026082F00LogP5 * (q11EdgeS005G026082F00LogY ^ 2)) = N3.frac (24976060525542131155518645518389983129960906785738146393241998133029366643039460501049456074784774324842882191666352748863636879893361) (6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24976060525542131155518645518389983129960906785738146393241998133029366643039460501049456074784774324842882191666352748863636879893361 : Int) * 6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625 = (24976060525542131155518645518389983129960906785738146393241998133029366643039460501049456074784774324842882191666352748863636879893361 : Int) * 6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G026082F00LogP5 * (q11EdgeS005G026082F00LogY ^ 2)) = q11EdgeS005G026082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00LogY ^ 2) 5 q11EdgeS005G026082F00LogP5 q11EdgeS005G026082F00LogP6 q11EdgeS005G026082F00LogP5_exact hBridge19
def q11EdgeS005G026082F00LogPositive : QI := ⟨((-69603809537 : Rat) / 549755813888), ((-271889881 : Rat) / 2147483648)⟩
theorem q11EdgeS005G026082F00LogPositive_exact : logPos q11EdgeS005G026082F00LogArgument q11EdgeS005G026082F00LogK = q11EdgeS005G026082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G026082F00LogArgument q11EdgeS005G026082F00LogK q11EdgeS005G026082F00LogDown q11EdgeS005G026082F00LogUp q11EdgeS005G026082F00LogY q11EdgeS005G026082F00LogH0 q11EdgeS005G026082F00LogP6 q11EdgeS005G026082F00LogPositive
    q11EdgeS005G026082F00LogDown_exact q11EdgeS005G026082F00LogUp_exact q11EdgeS005G026082F00LogY_exact q11EdgeS005G026082F00LogH0_exact q11EdgeS005G026082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F00LogDown = N3.frac (968756018659) (1099511627776) := by simp only [q11EdgeS005G026082F00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082F00LogUp = N3.frac (242189004665) (274877906944) := by simp only [q11EdgeS005G026082F00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082F00LogY = N3.frac (-130755609117) (2068267646435) := by simp only [q11EdgeS005G026082F00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G026082F00LogH0 = N3.frac (15777553550431711256075330016196068099627005601865272702528119181217280398263073598304560109046854641052999750691913566354724) (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875) := by simp only [q11EdgeS005G026082F00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082F00LogP6 = N3.frac (24976060525542131155518645518389983129960906785738146393241998133029366643039460501049456074784774324842882191666352748863636879893361) (6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625) := by simp only [q11EdgeS005G026082F00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (968756018659 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G026082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2068267646435 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-130755609117 : Int) * 1 < (0 : Int) * 2068267646435 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G026082F00LogY) = N3.frac (130755609117) (2068267646435) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-130755609117) (2068267646435))
  have hInt18 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-130755609117 : Int) * (15777553550431711256075330016196068099627005601865272702528119181217280398263073598304560109046854641052999750691913566354724 : Int) * (32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625 : Int) = (-2063003624862784383600794943104510359667141757974664923588376969360436804001072537154913735537161420883843376681770300575027733910418708 : Int) * 2068267646435 * 15756511445450828271727271883607715244566605861786634663837199011161400073178657663628270433415596181435961089529114638671875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0) = N3.frac (-2063003624862784383600794943104510359667141757974664923588376969360436804001072537154913735537161420883843376681770300575027733910418708) (32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2063003624862784383600794943104510359667141757974664923588376969360436804001072537154913735537161420883843376681770300575027733910418708 : Int) * (32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625 : Int) = (-4126007249725568767201589886209020719334283515949329847176753938720873608002145074309827471074322841767686753363540601150055467820837416 : Int) * 1 * 32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0)) = N3.frac (-4126007249725568767201589886209020719334283515949329847176753938720873608002145074309827471074322841767686753363540601150055467820837416) (32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12673238246817104890785817108066190689647247193952934004840903148032779486750685002505558493383619594275518778650500228049020471619014676472812741431453857421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (130755609117 : Int) * (24976060525542131155518645518389983129960906785738146393241998133029366643039460501049456074784774324842882191666352748863636879893361 : Int) * (12673238246817104890785817108066190689647247193952934004840903148032779486750685002505558493383619594275518778650500228049020471619014676472812741431453857421875 : Int) = (3265760007360320495886143550807884469309392539166849940110874078270431631859346166081783646800019071522213486293205894911452169802361787559372237 : Int) * 2068267646435 * 6127465305886072678393275747719700944057207034842360505930612196963682127371770180027676391487477904481258752041201088783602235006942473945556640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) = N3.frac (3265760007360320495886143550807884469309392539166849940110874078270431631859346166081783646800019071522213486293205894911452169802361787559372237) (12673238246817104890785817108066190689647247193952934004840903148032779486750685002505558493383619594275518778650500228049020471619014676472812741431453857421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2068267646435 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-130755609117 : Int) * (-130755609117 : Int) * (4277731057289774168209225 : Int) = (17097029315557693519689 : Int) * 2068267646435 * 2068267646435 := by decide +kernel
  have hBridge37 : (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) = N3.frac (17097029315557693519689) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G026082F00LogY ^ 2) = (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogY) := pow_two q11EdgeS005G026082F00LogY
  have hBridge39 : (q11EdgeS005G026082F00LogY ^ 2) = N3.frac (17097029315557693519689) (4277731057289774168209225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4277731057289774168209225 - (17097029315557693519689 : Int) * 1) * (4277731057289774168209225 : Int) = (4260634027974216474689536 : Int) * 1 * 4277731057289774168209225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2)) = N3.frac (4260634027974216474689536) (4277731057289774168209225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12673238246817104890785817108066190689647247193952934004840903148032779486750685002505558493383619594275518778650500228049020471619014676472812741431453857421875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4277731057289774168209225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (12622586459005517498857005914957449381350258585623743045176525142324128738600225933713237568797318120983753786209792324266340393807608382798327028121600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4260634027974216474689536 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3265760007360320495886143550807884469309392539166849940110874078270431631859346166081783646800019071522213486293205894911452169802361787559372237 : Int) * 4277731057289774168209225 * (12622586459005517498857005914957449381350258585623743045176525142324128738600225933713237568797318120983753786209792324266340393807608382798327028121600000000000 : Int) = (3265760007360320495886143550807884469309392539166849940110874078270431631859346166081783646800019071522213486293205894911452169802361787559372237 : Int) * 12673238246817104890785817108066190689647247193952934004840903148032779486750685002505558493383619594275518778650500228049020471619014676472812741431453857421875 * (4260634027974216474689536 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2))) = N3.frac (3265760007360320495886143550807884469309392539166849940110874078270431631859346166081783646800019071522213486293205894911452169802361787559372237) (12622586459005517498857005914957449381350258585623743045176525142324128738600225933713237568797318120983753786209792324266340393807608382798327028121600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12622586459005517498857005914957449381350258585623743045176525142324128738600225933713237568797318120983753786209792324266340393807608382798327028121600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3265760007360320495886143550807884469309392539166849940110874078270431631859346166081783646800019071522213486293205894911452169802361787559372237 : Int) * (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) = (3265760007360320495886143550807884469309392539166849940110874078270431631859346166081783646800019071522213486293205894911452169802361787559372237 : Int) * 1 * 12622586459005517498857005914957449381350258585623743045176525142324128738600225933713237568797318120983753786209792324266340393807608382798327028121600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2)))) = N3.frac (3265760007360320495886143550807884469309392539166849940110874078270431631859346166081783646800019071522213486293205894911452169802361787559372237) (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G026082F00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G026082F00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G026082F00LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G026082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((242189004665 : Int) * 1099511627776 - (968756018659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G026082F00LogUp - q11EdgeS005G026082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (968756018659 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (968756018659 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (968756018659 : Int) = (1 : Int) * 1099511627776 * (968756018659 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082F00LogUp - q11EdgeS005G026082F00LogDown) / q11EdgeS005G026082F00LogDown) = N3.frac (1) (968756018659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-4126007249725568767201589886209020719334283515949329847176753938720873608002145074309827471074322841767686753363540601150055467820837416 : Int) * 6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 - (3265760007360320495886143550807884469309392539166849940110874078270431631859346166081783646800019071522213486293205894911452169802361787559372237 : Int) * 32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625) * (1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000 : Int) = (-159812789889537643505080081560968643071813743501245903511956479911384023373627750023346723929747519574878523607424647874291999340364374553741192928740240351529 : Int) * 32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625 * 6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2))))) = N3.frac (-159812789889537643505080081560968643071813743501245903511956479911384023373627750023346723929747519574878523607424647874291999340364374553741192928740240351529) (1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G026082F00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-159812789889537643505080081560968643071813743501245903511956479911384023373627750023346723929747519574878523607424647874291999340364374553741192928740240351529 : Int) * 1 + (0 : Int) * 1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000) * (1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000 : Int) = (-159812789889537643505080081560968643071813743501245903511956479911384023373627750023346723929747519574878523607424647874291999340364374553741192928740240351529 : Int) * 1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2))))) + ((q11EdgeS005G026082F00LogK : Rat) * L2.lo)) = N3.frac (-159812789889537643505080081560968643071813743501245903511956479911384023373627750023346723929747519574878523607424647874291999340364374553741192928740240351529) (1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-4126007249725568767201589886209020719334283515949329847176753938720873608002145074309827471074322841767686753363540601150055467820837416 : Int) * 6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 + (3265760007360320495886143550807884469309392539166849940110874078270431631859346166081783646800019071522213486293205894911452169802361787559372237 : Int) * 32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625) * (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) = (-799063949447681686005385687163851443071967101737290898774704065857039895119982209253469900956405434307099017998980194944487410290032049864366359920126083013171 : Int) * 32588682843308724477086723270912678465687444327353717780313751004817498225272659055225018792050172492400928481312620256135184340478515625 * 6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2))))) = N3.frac (-799063949447681686005385687163851443071967101737290898774704065857039895119982209253469900956405434307099017998980194944487410290032049864366359920126083013171) (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (968756018659 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-799063949447681686005385687163851443071967101737290898774704065857039895119982209253469900956405434307099017998980194944487410290032049864366359920126083013171 : Int) * 968756018659 + (1 : Int) * 6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000) * (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) = (-799063949441166843147181654509396185341436327531297425306483327013556606768108892327746713229271193090734059016183590605414355981858423212565385788926083013171 : Int) * 6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 * 968756018659 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2))))) + ((q11EdgeS005G026082F00LogUp - q11EdgeS005G026082F00LogDown) / q11EdgeS005G026082F00LogDown)) = N3.frac (-799063949441166843147181654509396185341436327531297425306483327013556606768108892327746713229271193090734059016183590605414355981858423212565385788926083013171) (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G026082F00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-799063949441166843147181654509396185341436327531297425306483327013556606768108892327746713229271193090734059016183590605414355981858423212565385788926083013171 : Int) * 1 + (0 : Int) * 6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000) * (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Int) = (-799063949441166843147181654509396185341436327531297425306483327013556606768108892327746713229271193090734059016183590605414355981858423212565385788926083013171 : Int) * 6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2))))) + ((q11EdgeS005G026082F00LogUp - q11EdgeS005G026082F00LogDown) / q11EdgeS005G026082F00LogDown)) + ((q11EdgeS005G026082F00LogK : Rat) * L2.hi)) = N3.frac (-799063949441166843147181654509396185341436327531297425306483327013556606768108892327746713229271193090734059016183590605414355981858423212565385788926083013171) (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000 : Nat) := by decide +kernel
  have hInt114 : (-139207619074 : Int) * 1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000 ≤ (-159812789889537643505080081560968643071813743501245903511956479911384023373627750023346723929747519574878523607424647874291999340364374553741192928740240351529 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-159812789889537643505080081560968643071813743501245903511956479911384023373627750023346723929747519574878523607424647874291999340364374553741192928740240351529 : Int) * 1099511627776 < ((-139207619074 : Int)+1) * 1262258645900551749885700591495744938135025858562374304517652514232412873860022593371323756879731812098375378620979232426634039380760838279832702812160000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2))))) + ((q11EdgeS005G026082F00LogK : Rat) * L2.lo))) = N3.frac (-139207619074) 1099511627776 := root129_rdn_cert (-139207619074 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 : Nat) := by decide +kernel
  have hInt118 : ((-139207619072 : Int)-1) * 6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 < (-799063949441166843147181654509396185341436327531297425306483327013556606768108892327746713229271193090734059016183590605414355981858423212565385788926083013171 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-799063949441166843147181654509396185341436327531297425306483327013556606768108892327746713229271193090734059016183590605414355981858423212565385788926083013171 : Int) * 1099511627776 ≤ (-139207619072 : Int) * 6311293229502758749428502957478724690675129292811871522588262571162064369300112966856618784398659060491876893104896162133170196903804191399163514060800000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2))))) + ((q11EdgeS005G026082F00LogUp - q11EdgeS005G026082F00LogDown) / q11EdgeS005G026082F00LogDown)) + ((q11EdgeS005G026082F00LogK : Rat) * L2.hi))) = N3.frac (-139207619072) 1099511627776 := root129_rup_cert (-139207619072 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G026082F00LogPositive.lo = N3.frac (-69603809537) (549755813888) := by simp only [q11EdgeS005G026082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G026082F00LogPositive.hi = N3.frac (-271889881) (2147483648) := by simp only [q11EdgeS005G026082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-139207619074 : Int) * 549755813888 = (-69603809537 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2))))) + ((q11EdgeS005G026082F00LogK : Rat) * L2.lo))) = q11EdgeS005G026082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-139207619072 : Int) * 2147483648 = (-271889881 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G026082F00LogY * q11EdgeS005G026082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G026082F00LogY) * q11EdgeS005G026082F00LogP6) / ((1 : Rat) - (q11EdgeS005G026082F00LogY ^ 2))))) + ((q11EdgeS005G026082F00LogUp - q11EdgeS005G026082F00LogDown) / q11EdgeS005G026082F00LogDown)) + ((q11EdgeS005G026082F00LogK : Rat) * L2.hi))) = q11EdgeS005G026082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G026082F00LogValue : QI := ⟨((-69603809537 : Rat) / 549755813888), ((-271889881 : Rat) / 2147483648)⟩
theorem q11EdgeS005G026082F00LogValue_exact : logI q11EdgeS005G026082F00LogArgument = q11EdgeS005G026082F00LogValue := by
  refine q11LogI082_exact q11EdgeS005G026082F00LogArgument q11EdgeS005G026082F00LogK q11EdgeS005G026082F00LogPositive q11EdgeS005G026082F00LogValue q11EdgeS005G026082F00LogK_exact q11EdgeS005G026082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F00LogArgument = N3.frac (122925900529281645049392547001198013088924921) (139517540416232055270338490418914648025000000) := by simp only [q11EdgeS005G026082F00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (139517540416232055270338490418914648025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 139517540416232055270338490418914648025000000 < (122925900529281645049392547001198013088924921 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G026082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F00LogPositive.lo = N3.frac (-69603809537) (549755813888) := by simp only [q11EdgeS005G026082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G026082F00LogPositive.hi = N3.frac (-271889881) (2147483648) := by simp only [q11EdgeS005G026082F00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G026082F00LogValue.lo = N3.frac (-69603809537) (549755813888) := by simp only [q11EdgeS005G026082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G026082F00LogValue.hi = N3.frac (-271889881) (2147483648) := by simp only [q11EdgeS005G026082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-69603809537 : Int) * 549755813888 = (-69603809537 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G026082F00LogPositive.lo = q11EdgeS005G026082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-271889881 : Int) * 2147483648 = (-271889881 : Int) * 2147483648 := by decide +kernel
  have hBridge20 : q11EdgeS005G026082F00LogPositive.hi = q11EdgeS005G026082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G026082F00AtanMagnitude : Rat := ((7327501665581048801589 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082F00AtanReduced : Rat := ((7327501665581048801589 : Rat) / 8320674243725000000000)
def q11EdgeS005G026082F00AtanRatio : Rat := ((4347983931149195206356 : Rat) / 55265201971643146404767)
def q11EdgeS005G026082F00AtanDown : Rat := ((86503961247 : Rat) / 1099511627776)
def q11EdgeS005G026082F00AtanUp : Rat := ((2703248789 : Rat) / 34359738368)
def q11EdgeS005G026082F00AtanIndex : Nat := 3
theorem q11EdgeS005G026082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G026082F00AtanArgument = q11EdgeS005G026082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G026082F00AtanArgument = N3.frac (7327501665581048801589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 8320674243725000000000 ≤ (7327501665581048801589 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G026082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082F00AtanMagnitude = N3.frac (7327501665581048801589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7327501665581048801589 : Int) * 8320674243725000000000 = (7327501665581048801589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082F00AtanArgument = q11EdgeS005G026082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G026082F00AtanMagnitude = q11EdgeS005G026082F00AtanReduced := by
  have hBridge1 : q11EdgeS005G026082F00AtanMagnitude = N3.frac (7327501665581048801589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7327501665581048801589 : Int) * 1 ≤ (1 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G026082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G026082F00AtanReduced = N3.frac (7327501665581048801589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7327501665581048801589 : Int) * 8320674243725000000000 = (7327501665581048801589 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G026082F00AtanMagnitude = q11EdgeS005G026082F00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G026082F00AtanIndex_exact : atIdx q11EdgeS005G026082F00AtanReduced = q11EdgeS005G026082F00AtanIndex := by
  have hBridge1 : q11EdgeS005G026082F00AtanReduced = N3.frac (7327501665581048801589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 8320674243725000000000 ≤ (7327501665581048801589 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 8320674243725000000000 ≤ (7327501665581048801589 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 8320674243725000000000 ≤ (7327501665581048801589 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G026082F00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G026082F00AtanIndex]
theorem q11EdgeS005G026082F00AtanRatio_exact : (q11EdgeS005G026082F00AtanReduced - (q11EdgeS005G026082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G026082F00AtanReduced * ((q11EdgeS005G026082F00AtanIndex : Rat) / 4)) = q11EdgeS005G026082F00AtanRatio := by
  have hBridge1 : q11EdgeS005G026082F00AtanReduced = N3.frac (7327501665581048801589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G026082F00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G026082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G026082F00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G026082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7327501665581048801589 : Int) * 4 - (3 : Int) * 8320674243725000000000) * (8320674243725000000000 : Int) = (1086995982787298801589 : Int) * 8320674243725000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G026082F00AtanReduced - ((q11EdgeS005G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1086995982787298801589) (8320674243725000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7327501665581048801589 : Int) * (3 : Int) * (33282696974900000000000 : Int) = (21982504996743146404767 : Int) * 8320674243725000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G026082F00AtanReduced * ((q11EdgeS005G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21982504996743146404767) (33282696974900000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 33282696974900000000000 + (21982504996743146404767 : Int) * 1) * (33282696974900000000000 : Int) = (55265201971643146404767 : Int) * 1 * 33282696974900000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G026082F00AtanReduced * ((q11EdgeS005G026082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (55265201971643146404767) (33282696974900000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8320674243725000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (33282696974900000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (55265201971643146404767 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (55265201971643146404767 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1086995982787298801589 : Int) * 33282696974900000000000 * (55265201971643146404767 : Int) = (4347983931149195206356 : Int) * 8320674243725000000000 * (55265201971643146404767 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G026082F00AtanReduced - ((q11EdgeS005G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082F00AtanReduced * ((q11EdgeS005G026082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4347983931149195206356) (55265201971643146404767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G026082F00AtanRatio = N3.frac (4347983931149195206356) (55265201971643146404767) := by simp only [q11EdgeS005G026082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (55265201971643146404767 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (55265201971643146404767 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (4347983931149195206356 : Int) * 55265201971643146404767 = (4347983931149195206356 : Int) * 55265201971643146404767 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G026082F00AtanReduced - ((q11EdgeS005G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G026082F00AtanReduced * ((q11EdgeS005G026082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G026082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G026082F00AtanDown_exact : rdn q11EdgeS005G026082F00AtanRatio = q11EdgeS005G026082F00AtanDown := by
  have hBridge1 : q11EdgeS005G026082F00AtanRatio = N3.frac (4347983931149195206356) (55265201971643146404767) := by simp only [q11EdgeS005G026082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (55265201971643146404767 : Nat) := by decide +kernel
  have hInt3 : (86503961247 : Int) * 55265201971643146404767 ≤ (4347983931149195206356 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4347983931149195206356 : Int) * 1099511627776 < ((86503961247 : Int)+1) * 55265201971643146404767 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G026082F00AtanRatio) = N3.frac (86503961247) 1099511627776 := root129_rdn_cert (86503961247 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86503961247 : Int) * 1099511627776 = (86503961247 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G026082F00AtanRatio) = q11EdgeS005G026082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G026082F00AtanUp_exact : rup q11EdgeS005G026082F00AtanRatio = q11EdgeS005G026082F00AtanUp := by
  have hBridge1 : q11EdgeS005G026082F00AtanRatio = N3.frac (4347983931149195206356) (55265201971643146404767) := by simp only [q11EdgeS005G026082F00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (55265201971643146404767 : Nat) := by decide +kernel
  have hInt3 : ((86503961248 : Int)-1) * 55265201971643146404767 < (4347983931149195206356 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (4347983931149195206356 : Int) * 1099511627776 ≤ (86503961248 : Int) * 55265201971643146404767 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G026082F00AtanRatio) = N3.frac (86503961248) 1099511627776 := root129_rup_cert (86503961248 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G026082F00AtanUp = N3.frac (2703248789) (34359738368) := by simp only [q11EdgeS005G026082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (86503961248 : Int) * 34359738368 = (2703248789 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G026082F00AtanRatio) = q11EdgeS005G026082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G026082F00AtanH0 : Rat := ((90192961603473660623755573636754314897010214061754316111197435886849735830223460823704371246647534037180507137398587412727 : Rat) / (35 * 2 ^ 400))
def q11EdgeS005G026082F00AtanH1 : Rat := ((74483122666266836203491919791156975095885574359473498570695168343207211947527515162407958073646811 : Rat) / (105 * 2 ^ 320))
def q11EdgeS005G026082F00AtanH2 : Rat := ((12313509759691240633326537579591924497445928662714368803056474565336468087 : Rat) / (35 * 2 ^ 240))
def q11EdgeS005G026082F00AtanH3 : Rat := ((1454501248310395860254279711472554900820159364341 : Rat) / (7 * 2 ^ 160))
def q11EdgeS005G026082F00AtanH4 : Rat := ((1202803417996192601964805 : Rat) / (9 * 2 ^ 80))
def q11EdgeS005G026082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G026082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G026082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G026082F00AtanP1 : Rat := ((7482935311422477795009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G026082F00AtanP2 : Rat := ((55994320874933414741951018812873666625310081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G026082F00AtanP3 : Rat := ((419001880914160021162621520427152022531318954897912148211779185729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G026082F00AtanP4 : Rat := ((3135363970245003973015525775479008789124748449301869532739544220100668249466589400226561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G026082F00AtanP5 : Rat := ((23461725767108115207712942140580576673568109389267807608744651876250446195837879635735705337218760296315034049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G026082F00AtanP6 : Rat := ((175562576209603935811644949866914827056770204644605436818188600914726939629540494001084506513108988863300126096085095292038277261441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G026082F00AtanH6_exact : hsum (-q11EdgeS005G026082F00AtanDown ^ 2) 6 0 = q11EdgeS005G026082F00AtanH6 := by
  have hBridge1 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge8 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (-7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G026082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G026082F00AtanH5_exact : hsum (-q11EdgeS005G026082F00AtanDown ^ 2) 5 1 = q11EdgeS005G026082F00AtanH5 := by
  have hBridge1 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge8 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (-7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G026082F00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7482935311422477795009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH6)) = q11EdgeS005G026082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F00AtanDown ^ 2) 5 0 q11EdgeS005G026082F00AtanH6 q11EdgeS005G026082F00AtanH5 q11EdgeS005G026082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f43ad63e47c08cca : q11EdgeS005G026082F00AtanH4 = N3.frac (1202803417996192601964805) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanH4_exact : hsum (-q11EdgeS005G026082F00AtanDown ^ 2) 4 2 = q11EdgeS005G026082F00AtanH4 := by
  have hBridge1 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge8 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (-7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F00AtanH4 = N3.frac (1202803417996192601964805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f43ad63e47c08cca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G026082F00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7482935311422477795009 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-680266846492952526819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH5) = N3.frac (-680266846492952526819) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-680266846492952526819 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1202803417996192601964805 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH5)) = N3.frac (1202803417996192601964805) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1202803417996192601964805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1202803417996192601964805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH5)) = q11EdgeS005G026082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F00AtanDown ^ 2) 4 1 q11EdgeS005G026082F00AtanH5 q11EdgeS005G026082F00AtanH4 q11EdgeS005G026082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8cdebbc40aeb3851 : q11EdgeS005G026082F00AtanH3 = N3.frac (1454501248310395860254279711472554900820159364341) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanH3_exact : hsum (-q11EdgeS005G026082F00AtanDown ^ 2) 3 3 = q11EdgeS005G026082F00AtanH3 := by
  have hBridge1 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge8 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (-7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F00AtanH3 = N3.frac (1454501248310395860254279711472554900820159364341) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8cdebbc40aeb3851
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F00AtanH4 = N3.frac (1202803417996192601964805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f43ad63e47c08cca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7482935311422477795009 : Int) * (1202803417996192601964805 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-1000055574358151135629303034818302690824739805 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH4) = N3.frac (-1000055574358151135629303034818302690824739805) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-1000055574358151135629303034818302690824739805 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1454501248310395860254279711472554900820159364341 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH4)) = N3.frac (1454501248310395860254279711472554900820159364341) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1454501248310395860254279711472554900820159364341 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1454501248310395860254279711472554900820159364341 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH4)) = q11EdgeS005G026082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F00AtanDown ^ 2) 3 2 q11EdgeS005G026082F00AtanH4 q11EdgeS005G026082F00AtanH3 q11EdgeS005G026082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_462c45340c538172 : q11EdgeS005G026082F00AtanH2 = N3.frac (12313509759691240633326537579591924497445928662714368803056474565336468087) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanH2_exact : hsum (-q11EdgeS005G026082F00AtanDown ^ 2) 2 4 = q11EdgeS005G026082F00AtanH2 := by
  have hBridge1 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge8 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (-7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F00AtanH2 = N3.frac (12313509759691240633326537579591924497445928662714368803056474565336468087) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_462c45340c538172
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F00AtanH3 = N3.frac (1454501248310395860254279711472554900820159364341) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8cdebbc40aeb3851
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-7482935311422477795009 : Int) * (1454501248310395860254279711472554900820159364341 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-10883938751489934751308985121701022669291723082992780758953768742374069 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH3) = N3.frac (-10883938751489934751308985121701022669291723082992780758953768742374069) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-10883938751489934751308985121701022669291723082992780758953768742374069 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12313509759691240633326537579591924497445928662714368803056474565336468087 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH3)) = N3.frac (12313509759691240633326537579591924497445928662714368803056474565336468087) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12313509759691240633326537579591924497445928662714368803056474565336468087 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12313509759691240633326537579591924497445928662714368803056474565336468087 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH3)) = q11EdgeS005G026082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F00AtanDown ^ 2) 2 3 q11EdgeS005G026082F00AtanH3 q11EdgeS005G026082F00AtanH2 q11EdgeS005G026082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_80384fbebea00526 : q11EdgeS005G026082F00AtanH1 = N3.frac (74483122666266836203491919791156975095885574359473498570695168343207211947527515162407958073646811) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanH1_exact : hsum (-q11EdgeS005G026082F00AtanDown ^ 2) 1 5 = q11EdgeS005G026082F00AtanH1 := by
  have hBridge1 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge8 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (-7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F00AtanH1 = N3.frac (74483122666266836203491919791156975095885574359473498570695168343207211947527515162407958073646811) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80384fbebea00526
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F00AtanH2 = N3.frac (12313509759691240633326537579591924497445928662714368803056474565336468087) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_462c45340c538172
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-7482935311422477795009 : Int) * (12313509759691240633326537579591924497445928662714368803056474565336468087 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-92141196988338893444613308259116305069694641003116125817095976856826151598301362798571656377783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH2) = N3.frac (-92141196988338893444613308259116305069694641003116125817095976856826151598301362798571656377783) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-92141196988338893444613308259116305069694641003116125817095976856826151598301362798571656377783 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74483122666266836203491919791156975095885574359473498570695168343207211947527515162407958073646811 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH2)) = N3.frac (74483122666266836203491919791156975095885574359473498570695168343207211947527515162407958073646811) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74483122666266836203491919791156975095885574359473498570695168343207211947527515162407958073646811 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74483122666266836203491919791156975095885574359473498570695168343207211947527515162407958073646811 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH2)) = q11EdgeS005G026082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F00AtanDown ^ 2) 1 4 q11EdgeS005G026082F00AtanH2 q11EdgeS005G026082F00AtanH1 q11EdgeS005G026082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5460f3ba9bc5a2c6 : q11EdgeS005G026082F00AtanH0 = N3.frac (90192961603473660623755573636754314897010214061754316111197435886849735830223460823704371246647534037180507137398587412727) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanH0_exact : hsum (-q11EdgeS005G026082F00AtanDown ^ 2) 0 6 = q11EdgeS005G026082F00AtanH0 := by
  have hBridge1 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge8 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (-7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G026082F00AtanH0 = N3.frac (90192961603473660623755573636754314897010214061754316111197435886849735830223460823704371246647534037180507137398587412727) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5460f3ba9bc5a2c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G026082F00AtanH1 = N3.frac (74483122666266836203491919791156975095885574359473498570695168343207211947527515162407958073646811) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80384fbebea00526
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-7482935311422477795009 : Int) * (74483122666266836203491919791156975095885574359473498570695168343207211947527515162407958073646811 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-185784129568140014201597383351100704529488687268506837875641592072930940365980988333216118157290063076103881647574855433 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH1) = N3.frac (-185784129568140014201597383351100704529488687268506837875641592072930940365980988333216118157290063076103881647574855433) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-185784129568140014201597383351100704529488687268506837875641592072930940365980988333216118157290063076103881647574855433 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90192961603473660623755573636754314897010214061754316111197435886849735830223460823704371246647534037180507137398587412727 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH1)) = N3.frac (90192961603473660623755573636754314897010214061754316111197435886849735830223460823704371246647534037180507137398587412727) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90192961603473660623755573636754314897010214061754316111197435886849735830223460823704371246647534037180507137398587412727 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90192961603473660623755573636754314897010214061754316111197435886849735830223460823704371246647534037180507137398587412727 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G026082F00AtanDown ^ 2)) * q11EdgeS005G026082F00AtanH1)) = q11EdgeS005G026082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G026082F00AtanDown ^ 2) 0 5 q11EdgeS005G026082F00AtanH1 q11EdgeS005G026082F00AtanH0 q11EdgeS005G026082F00AtanH1_exact hBridge33
theorem q11EdgeS005G026082F00AtanP0_exact : (q11EdgeS005G026082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G026082F00AtanP0 := by
  have hBridge1 : q11EdgeS005G026082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G026082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_35cf319bcd335890 : q11EdgeS005G026082F00AtanP1 = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanP1_exact : (q11EdgeS005G026082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G026082F00AtanP1 := by
  have hBridge1 : q11EdgeS005G026082F00AtanP1 = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35cf319bcd335890
  have hBridge2 : q11EdgeS005G026082F00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G026082F00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge10 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7482935311422477795009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F00AtanP0 * (q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7482935311422477795009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7482935311422477795009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F00AtanP0 * (q11EdgeS005G026082F00AtanDown ^ 2)) = q11EdgeS005G026082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00AtanDown ^ 2) 0 q11EdgeS005G026082F00AtanP0 q11EdgeS005G026082F00AtanP1 q11EdgeS005G026082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2144b5f08433fa50 : q11EdgeS005G026082F00AtanP2 = N3.frac (55994320874933414741951018812873666625310081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanP2_exact : (q11EdgeS005G026082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G026082F00AtanP2 := by
  have hBridge1 : q11EdgeS005G026082F00AtanP2 = N3.frac (55994320874933414741951018812873666625310081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2144b5f08433fa50
  have hBridge2 : q11EdgeS005G026082F00AtanP1 = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35cf319bcd335890
  have hBridge3 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge10 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7482935311422477795009 : Int) * (7482935311422477795009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (55994320874933414741951018812873666625310081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F00AtanP1 * (q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (55994320874933414741951018812873666625310081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55994320874933414741951018812873666625310081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (55994320874933414741951018812873666625310081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F00AtanP1 * (q11EdgeS005G026082F00AtanDown ^ 2)) = q11EdgeS005G026082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00AtanDown ^ 2) 1 q11EdgeS005G026082F00AtanP1 q11EdgeS005G026082F00AtanP2 q11EdgeS005G026082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0f1366daffb9d31d : q11EdgeS005G026082F00AtanP3 = N3.frac (419001880914160021162621520427152022531318954897912148211779185729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanP3_exact : (q11EdgeS005G026082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G026082F00AtanP3 := by
  have hBridge1 : q11EdgeS005G026082F00AtanP3 = N3.frac (419001880914160021162621520427152022531318954897912148211779185729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f1366daffb9d31d
  have hBridge2 : q11EdgeS005G026082F00AtanP2 = N3.frac (55994320874933414741951018812873666625310081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2144b5f08433fa50
  have hBridge3 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge10 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55994320874933414741951018812873666625310081 : Int) * (7482935311422477795009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (419001880914160021162621520427152022531318954897912148211779185729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F00AtanP2 * (q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (419001880914160021162621520427152022531318954897912148211779185729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419001880914160021162621520427152022531318954897912148211779185729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (419001880914160021162621520427152022531318954897912148211779185729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F00AtanP2 * (q11EdgeS005G026082F00AtanDown ^ 2)) = q11EdgeS005G026082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00AtanDown ^ 2) 2 q11EdgeS005G026082F00AtanP2 q11EdgeS005G026082F00AtanP3 q11EdgeS005G026082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0886dd6519c7c5b6 : q11EdgeS005G026082F00AtanP4 = N3.frac (3135363970245003973015525775479008789124748449301869532739544220100668249466589400226561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanP4_exact : (q11EdgeS005G026082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G026082F00AtanP4 := by
  have hBridge1 : q11EdgeS005G026082F00AtanP4 = N3.frac (3135363970245003973015525775479008789124748449301869532739544220100668249466589400226561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0886dd6519c7c5b6
  have hBridge2 : q11EdgeS005G026082F00AtanP3 = N3.frac (419001880914160021162621520427152022531318954897912148211779185729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0f1366daffb9d31d
  have hBridge3 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge10 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (419001880914160021162621520427152022531318954897912148211779185729 : Int) * (7482935311422477795009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3135363970245003973015525775479008789124748449301869532739544220100668249466589400226561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F00AtanP3 * (q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (3135363970245003973015525775479008789124748449301869532739544220100668249466589400226561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3135363970245003973015525775479008789124748449301869532739544220100668249466589400226561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3135363970245003973015525775479008789124748449301869532739544220100668249466589400226561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F00AtanP3 * (q11EdgeS005G026082F00AtanDown ^ 2)) = q11EdgeS005G026082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00AtanDown ^ 2) 3 q11EdgeS005G026082F00AtanP3 q11EdgeS005G026082F00AtanP4 q11EdgeS005G026082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0ac7d9ac3f585beb : q11EdgeS005G026082F00AtanP5 = N3.frac (23461725767108115207712942140580576673568109389267807608744651876250446195837879635735705337218760296315034049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanP5_exact : (q11EdgeS005G026082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G026082F00AtanP5 := by
  have hBridge1 : q11EdgeS005G026082F00AtanP5 = N3.frac (23461725767108115207712942140580576673568109389267807608744651876250446195837879635735705337218760296315034049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ac7d9ac3f585beb
  have hBridge2 : q11EdgeS005G026082F00AtanP4 = N3.frac (3135363970245003973015525775479008789124748449301869532739544220100668249466589400226561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0886dd6519c7c5b6
  have hBridge3 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge10 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3135363970245003973015525775479008789124748449301869532739544220100668249466589400226561 : Int) * (7482935311422477795009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23461725767108115207712942140580576673568109389267807608744651876250446195837879635735705337218760296315034049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F00AtanP4 * (q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (23461725767108115207712942140580576673568109389267807608744651876250446195837879635735705337218760296315034049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23461725767108115207712942140580576673568109389267807608744651876250446195837879635735705337218760296315034049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23461725767108115207712942140580576673568109389267807608744651876250446195837879635735705337218760296315034049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F00AtanP4 * (q11EdgeS005G026082F00AtanDown ^ 2)) = q11EdgeS005G026082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00AtanDown ^ 2) 4 q11EdgeS005G026082F00AtanP4 q11EdgeS005G026082F00AtanP5 q11EdgeS005G026082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f20dc5df7e327b40 : q11EdgeS005G026082F00AtanP6 = N3.frac (175562576209603935811644949866914827056770204644605436818188600914726939629540494001084506513108988863300126096085095292038277261441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanP6_exact : (q11EdgeS005G026082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G026082F00AtanP6 := by
  have hBridge1 : q11EdgeS005G026082F00AtanP6 = N3.frac (175562576209603935811644949866914827056770204644605436818188600914726939629540494001084506513108988863300126096085095292038277261441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f20dc5df7e327b40
  have hBridge2 : q11EdgeS005G026082F00AtanP5 = N3.frac (23461725767108115207712942140580576673568109389267807608744651876250446195837879635735705337218760296315034049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ac7d9ac3f585beb
  have hBridge3 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (86503961247 : Int) * (86503961247 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7482935311422477795009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G026082F00AtanDown ^ 2) = (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanDown) := pow_two q11EdgeS005G026082F00AtanDown
  have hBridge10 : (q11EdgeS005G026082F00AtanDown ^ 2) = N3.frac (7482935311422477795009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23461725767108115207712942140580576673568109389267807608744651876250446195837879635735705337218760296315034049 : Int) * (7482935311422477795009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (175562576209603935811644949866914827056770204644605436818188600914726939629540494001084506513108988863300126096085095292038277261441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G026082F00AtanP5 * (q11EdgeS005G026082F00AtanDown ^ 2)) = N3.frac (175562576209603935811644949866914827056770204644605436818188600914726939629540494001084506513108988863300126096085095292038277261441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175562576209603935811644949866914827056770204644605436818188600914726939629540494001084506513108988863300126096085095292038277261441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (175562576209603935811644949866914827056770204644605436818188600914726939629540494001084506513108988863300126096085095292038277261441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G026082F00AtanP5 * (q11EdgeS005G026082F00AtanDown ^ 2)) = q11EdgeS005G026082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G026082F00AtanDown ^ 2) 5 q11EdgeS005G026082F00AtanP5 q11EdgeS005G026082F00AtanP6 q11EdgeS005G026082F00AtanP5_exact hBridge19
def q11EdgeS005G026082F00AtanSeries : QI := ⟨((122617271705440304008747935116056689513868145713374007929650815697162318255935412713914430166666203256678752188626705723945035680488347993046182591267149311427 : Rat) / (455 * 2 ^ 520)), ((122617271706861762679221931715746203098140459142550121883542986855371223499125235383233034571381006627081557782439335256413459910999485796670129264430107726397 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS005G026082F00AtanShifted : QI := ⟨((107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491 : Rat) / (43392181396484375 * 2 ^ 520)), ((107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS005G026082F00AtanPositive : QI := ⟨((107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491 : Rat) / (43392181396484375 * 2 ^ 520)), ((107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349 : Rat) / (43392181396484375 * 2 ^ 520))⟩
def q11EdgeS005G026082F00AtanValue : QI := ⟨((793863093797 : Rat) / 1099511627776), ((793863093799 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b1c54ed06457042d : q11EdgeS005G026082F00AtanSeries.lo = N3.frac (122617271705440304008747935116056689513868145713374007929650815697162318255935412713914430166666203256678752188626705723945035680488347993046182591267149311427) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_713ae32fc25dcada : q11EdgeS005G026082F00AtanSeries.hi = N3.frac (122617271706861762679221931715746203098140459142550121883542986855371223499125235383233034571381006627081557782439335256413459910999485796670129264430107726397) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanSeries_exact : atser q11EdgeS005G026082F00AtanRatio = q11EdgeS005G026082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G026082F00AtanRatio q11EdgeS005G026082F00AtanDown q11EdgeS005G026082F00AtanUp q11EdgeS005G026082F00AtanH0 q11EdgeS005G026082F00AtanP6 q11EdgeS005G026082F00AtanSeries
    q11EdgeS005G026082F00AtanDown_exact q11EdgeS005G026082F00AtanUp_exact q11EdgeS005G026082F00AtanH0_exact q11EdgeS005G026082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F00AtanDown = N3.frac (86503961247) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G026082F00AtanUp = N3.frac (2703248789) (34359738368) := by simp only [q11EdgeS005G026082F00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G026082F00AtanH0 = N3.frac (90192961603473660623755573636754314897010214061754316111197435886849735830223460823704371246647534037180507137398587412727) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5460f3ba9bc5a2c6
  have hBridge7 : q11EdgeS005G026082F00AtanP6 = N3.frac (175562576209603935811644949866914827056770204644605436818188600914726939629540494001084506513108988863300126096085095292038277261441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f20dc5df7e327b40
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (86503961247 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G026082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (86503961247 : Int) * (90192961603473660623755573636754314897010214061754316111197435886849735830223460823704371246647534037180507137398587412727 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (7802048455299044519182581989474050110711006353361169825718010736721816625169837626443945629304499363020376046557334309943078402590569 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanH0) = N3.frac (7802048455299044519182581989474050110711006353361169825718010736721816625169837626443945629304499363020376046557334309943078402590569) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (86503961247 : Int) * (175562576209603935811644949866914827056770204644605436818188600914726939629540494001084506513108988863300126096085095292038277261441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15186858288859063012669210234610858007168556851561208114126093718264687937300679429487050127382099070118268688345958481556781283864333551376927 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanP6) = N3.frac (15186858288859063012669210234610858007168556851561208114126093718264687937300679429487050127382099070118268688345958481556781283864333551376927) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (15186858288859063012669210234610858007168556851561208114126093718264687937300679429487050127382099070118268688345958481556781283864333551376927 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15186858288859063012669210234610858007168556851561208114126093718264687937300679429487050127382099070118268688345958481556781283864333551376927 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanP6) / (13 : Rat)) = N3.frac (15186858288859063012669210234610858007168556851561208114126093718264687937300679429487050127382099070118268688345958481556781283864333551376927) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((7802048455299044519182581989474050110711006353361169825718010736721816625169837626443945629304499363020376046557334309943078402590569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15186858288859063012669210234610858007168556851561208114126093718264687937300679429487050127382099070118268688345958481556781283864333551376927 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (122617271705440304008747935116056689513868145713374007929650815697162318255935412713914430166666203256678752188626705723945035680488347993046182591267149311427 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanH0) - ((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanP6) / (13 : Rat))) = N3.frac (122617271705440304008747935116056689513868145713374007929650815697162318255935412713914430166666203256678752188626705723945035680488347993046182591267149311427) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((7802048455299044519182581989474050110711006353361169825718010736721816625169837626443945629304499363020376046557334309943078402590569 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15186858288859063012669210234610858007168556851561208114126093718264687937300679429487050127382099070118268688345958481556781283864333551376927 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (122617271705441367088828155250467576358584568473434509728630424981730307082495691242070041214226267350187668935561614002753219897582056967736053094615745696317 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanH0) + ((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanP6) / (13 : Rat))) = N3.frac (122617271705441367088828155250467576358584568473434509728630424981730307082495691242070041214226267350187668935561614002753219897582056967736053094615745696317) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((2703248789 : Int) * 1099511627776 - (86503961247 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G026082F00AtanUp - q11EdgeS005G026082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((122617271705441367088828155250467576358584568473434509728630424981730307082495691242070041214226267350187668935561614002753219897582056967736053094615745696317 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (122617271706861762679221931715746203098140459142550121883542986855371223499125235383233034571381006627081557782439335256413459910999485796670129264430107726397 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanH0) + ((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G026082F00AtanUp - q11EdgeS005G026082F00AtanDown)) = N3.frac (122617271706861762679221931715746203098140459142550121883542986855371223499125235383233034571381006627081557782439335256413459910999485796670129264430107726397) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G026082F00AtanSeries.lo = N3.frac (122617271705440304008747935116056689513868145713374007929650815697162318255935412713914430166666203256678752188626705723945035680488347993046182591267149311427) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c54ed06457042d
  have hBridge52 : q11EdgeS005G026082F00AtanSeries.hi = N3.frac (122617271706861762679221931715746203098140459142550121883542986855371223499125235383233034571381006627081557782439335256413459910999485796670129264430107726397) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_713ae32fc25dcada
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (122617271705440304008747935116056689513868145713374007929650815697162318255935412713914430166666203256678752188626705723945035680488347993046182591267149311427 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (122617271705440304008747935116056689513868145713374007929650815697162318255935412713914430166666203256678752188626705723945035680488347993046182591267149311427 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanH0) - ((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanP6) / (13 : Rat))) = q11EdgeS005G026082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (122617271706861762679221931715746203098140459142550121883542986855371223499125235383233034571381006627081557782439335256413459910999485796670129264430107726397 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (122617271706861762679221931715746203098140459142550121883542986855371223499125235383233034571381006627081557782439335256413459910999485796670129264430107726397 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanH0) + ((q11EdgeS005G026082F00AtanDown * q11EdgeS005G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS005G026082F00AtanUp - q11EdgeS005G026082F00AtanDown)) = q11EdgeS005G026082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f81593c4b18e5c75 : q11EdgeS005G026082F00AtanShifted.lo = N3.frac (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00fabf7bc4f0cb13 : q11EdgeS005G026082F00AtanShifted.hi = N3.frac (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanShifted_exact : atanS q11EdgeS005G026082F00AtanReduced = q11EdgeS005G026082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G026082F00AtanReduced q11EdgeS005G026082F00AtanRatio q11EdgeS005G026082F00AtanIndex q11EdgeS005G026082F00AtanSeries q11EdgeS005G026082F00AtanShifted
    q11EdgeS005G026082F00AtanIndex_exact q11EdgeS005G026082F00AtanRatio_exact q11EdgeS005G026082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G026082F00AtanSeries.lo = N3.frac (122617271705440304008747935116056689513868145713374007929650815697162318255935412713914430166666203256678752188626705723945035680488347993046182591267149311427) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c54ed06457042d
  have hBridge9 : q11EdgeS005G026082F00AtanSeries.hi = N3.frac (122617271706861762679221931715746203098140459142550121883542986855371223499125235383233034571381006627081557782439335256413459910999485796670129264430107726397) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_713ae32fc25dcada
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((643501108793284386802 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (122617271705440304008747935116056689513868145713374007929650815697162318255935412713914430166666203256678752188626705723945035680488347993046182591267149311427 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G026082F00AtanSeries.lo) = N3.frac (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((643501108793284386803 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (122617271706861762679221931715746203098140459142550121883542986855371223499125235383233034571381006627081557782439335256413459910999485796670129264430107726397 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) = (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349 : Int) * 1000000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G026082F00AtanSeries.hi) = N3.frac (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G026082F00AtanShifted.lo = N3.frac (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f81593c4b18e5c75
  have hBridge21 : q11EdgeS005G026082F00AtanShifted.hi = N3.frac (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00fabf7bc4f0cb13
  have hInt22 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G026082F00AtanSeries.lo) = q11EdgeS005G026082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G026082F00AtanSeries.hi) = q11EdgeS005G026082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G026082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_af2e4ffc854dd9a5 : q11EdgeS005G026082F00AtanPositive.lo = N3.frac (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dae776232f7398f3 : q11EdgeS005G026082F00AtanPositive.hi = N3.frac (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G026082F00AtanPositive_exact : atanP q11EdgeS005G026082F00AtanMagnitude = q11EdgeS005G026082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G026082F00AtanMagnitude q11EdgeS005G026082F00AtanReduced q11EdgeS005G026082F00AtanShifted q11EdgeS005G026082F00AtanPositive
    q11EdgeS005G026082F00AtanReduced_exact q11EdgeS005G026082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F00AtanMagnitude = N3.frac (7327501665581048801589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7327501665581048801589 : Int) * 1 ≤ (1 : Int) * 8320674243725000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G026082F00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F00AtanShifted.lo = N3.frac (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f81593c4b18e5c75
  have hBridge10 : q11EdgeS005G026082F00AtanShifted.hi = N3.frac (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00fabf7bc4f0cb13
  have hBridge11 : q11EdgeS005G026082F00AtanPositive.lo = N3.frac (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af2e4ffc854dd9a5
  have hBridge12 : q11EdgeS005G026082F00AtanPositive.hi = N3.frac (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dae776232f7398f3
  have hInt13 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt14 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt15 : (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G026082F00AtanShifted.lo = q11EdgeS005G026082F00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : (((43392181396484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt19 : (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) = (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G026082F00AtanShifted.hi = q11EdgeS005G026082F00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G026082F00AtanValue_exact : atanI q11EdgeS005G026082F00AtanArgument = q11EdgeS005G026082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G026082F00AtanArgument q11EdgeS005G026082F00AtanMagnitude q11EdgeS005G026082F00AtanPositive q11EdgeS005G026082F00AtanValue
    q11EdgeS005G026082F00AtanMagnitude_exact q11EdgeS005G026082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F00AtanArgument = N3.frac (7327501665581048801589) (8320674243725000000000) := by simp only [q11EdgeS005G026082F00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (8320674243725000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 8320674243725000000000 ≤ (7327501665581048801589 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G026082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G026082F00AtanPositive.lo = N3.frac (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af2e4ffc854dd9a5
  have hBridge10 : q11EdgeS005G026082F00AtanPositive.hi = N3.frac (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349) (((43392181396484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dae776232f7398f3
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (793863093797 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) ≤ (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17577272093180394293686914816846278988082935249871429895200704964320145280015138960695498087208623699085646207896236301856785691548611193632875037238612486381610000518742016 rfl
  have hInt13 : (107536281376436938109399326110765008110798212782647980755845156891460610262038623352974667441108051325534286839545641070331355166046660688696016277560679378823914874816529491 : Int) * 1099511627776 < ((793863093797 : Int)+1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131362000566094060791913216388809482437774277845088018026289052284053942456397553286493291113620015451279697919907746929062599481289174190293572968077995513618389999481257983 rfl
  have hBridge14 : (rdn q11EdgeS005G026082F00AtanPositive.lo) = N3.frac (793863093797) 1099511627776 := root129_rdn_cert (793863093797 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((793863093799 : Int)-1) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) < (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17688744282760547181062271559686651873172748349412683518906815589114709917015827877771833258342293356669111744110414811242244458473957369978647834160186438965101964845645823 rfl
  have hInt17 : (107536281376572498972134667952211810945731560089945413742182910920638419712553136664959999498959630049657353542585107016884181011894047973816731602480655990098382399482002349 : Int) * 1099511627776 ≤ (793863093799 : Int) * ((43392181396484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131250528376513907904537859645969109552684464745546764402582941659259377819396864369416955942486345793696232383693568419677140714363828013947800171156421561034898035154354176 rfl
  have hBridge18 : (rup q11EdgeS005G026082F00AtanPositive.hi) = N3.frac (793863093799) 1099511627776 := root129_rup_cert (793863093799 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G026082F00AtanValue.lo = N3.frac (793863093797) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G026082F00AtanValue.hi = N3.frac (793863093799) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (793863093797 : Int) * 1099511627776 = (793863093797 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G026082F00AtanPositive.lo) = q11EdgeS005G026082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (793863093799 : Int) * 1099511627776 = (793863093799 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G026082F00AtanPositive.hi) = q11EdgeS005G026082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G026082F00 : EV := ⟨⟨((-83019806429 : Rat) / 549755813888), ((-166039612855 : Rat) / 1099511627776)⟩, ⟨((-69603809537 : Rat) / 1099511627776), ((-271889881 : Rat) / 4294967296)⟩, ⟨((793863093797 : Rat) / 1099511627776), ((793863093799 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G026082F00AtU_exact : edge q11EdgeS005G026082F00U q11EdgeS005G026082Y = q11EdgeS005G026082F00 := by
  refine q11Edge082_exact q11EdgeS005G026082F00U q11EdgeS005G026082Y q11EdgeS005G026082F00LogArgument q11EdgeS005G026082F00AtanArgument q11EdgeS005G026082F00LogValue q11EdgeS005G026082F00AtanValue q11EdgeS005G026082F00
    q11EdgeS005G026082F00LogArgument_exact q11EdgeS005G026082F00AtanArgument_exact q11EdgeS005G026082F00LogValue_exact q11EdgeS005G026082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G026082F00U = N3.frac (7327501665581048801589) (11811754332707400805000) := by simp only [q11EdgeS005G026082F00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 11811754332707400805000 ≤ (7327501665581048801589 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G026082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2362350866541480161 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2362350866541480161 ≤ (1664134848745000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G026082F00LogValue.lo = N3.frac (-69603809537) (549755813888) := by simp only [q11EdgeS005G026082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G026082F00LogValue.hi = N3.frac (-271889881) (2147483648) := by simp only [q11EdgeS005G026082F00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-69603809537 : Int) * (1099511627776 : Int) = (-69603809537 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.lo) = N3.frac (-69603809537) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-271889881 : Int) * (4294967296 : Int) = (-271889881 : Int) * 2 * 2147483648 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.hi) = N3.frac (-271889881) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G026082F00AtanValue.lo = N3.frac (793863093797) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G026082F00AtanValue.hi = N3.frac (793863093799) (1099511627776) := by simp only [q11EdgeS005G026082F00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-69603809537 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1169115437313 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.lo) - (1 : Rat)) = N3.frac (-1169115437313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (12987161233245334936227602759680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7327501665581048801589 : Int) * (-1169115437313 : Int) * (12987161233245334936227602759680000 : Int) = (-8566695314167523749914918304290357 : Int) * 11811754332707400805000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.lo) - (1 : Rat))) = N3.frac (-8566695314167523749914918304290357) (12987161233245334936227602759680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1664134848745000000 : Int) * (793863093797 : Int) * (40584878853891671675711258624 : Int) = (20642113117501692855230703125 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G026082Y * q11EdgeS005G026082F00AtanValue.lo) = N3.frac (20642113117501692855230703125) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12987161233245334936227602759680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (12987161233245334936227602759680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-8566695314167523749914918304290357 : Int) * 40584878853891671675711258624 + (20642113117501692855230703125 : Int) * 12987161233245334936227602759680000) * (12987161233245334936227602759680000 : Int) = (-1961219116566982036241093304290357 : Int) * 12987161233245334936227602759680000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F00AtanValue.lo)) = N3.frac (-1961219116566982036241093304290357) (12987161233245334936227602759680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-271889881 : Int) * 1 - (1 : Int) * 4294967296) * (4294967296 : Int) = (-4566857177 : Int) * 4294967296 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.hi) - (1 : Rat)) = N3.frac (-4566857177) (4294967296) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (50731098567364589594639073280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (7327501665581048801589 : Int) * (-4566857177 : Int) * (50731098567364589594639073280000 : Int) = (-33463653570938266594723973654253 : Int) * 11811754332707400805000 * 4294967296 := by decide +kernel
  have hBridge67 : (q11EdgeS005G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.hi) - (1 : Rat))) = N3.frac (-33463653570938266594723973654253) (50731098567364589594639073280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1664134848745000000 : Int) * (793863093799 : Int) * (40584878853891671675711258624 : Int) = (20642113117553697069253984375 : Int) * 2362350866541480161 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G026082Y * q11EdgeS005G026082F00AtanValue.hi) = N3.frac (20642113117553697069253984375) (40584878853891671675711258624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (50731098567364589594639073280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (40584878853891671675711258624 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (50731098567364589594639073280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-33463653570938266594723973654253 : Int) * 40584878853891671675711258624 + (20642113117553697069253984375 : Int) * 50731098567364589594639073280000) * (50731098567364589594639073280000 : Int) = (-7661012173996145258156493185503 : Int) * 50731098567364589594639073280000 * 40584878853891671675711258624 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F00AtanValue.hi)) = N3.frac (-7661012173996145258156493185503) (50731098567364589594639073280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12987161233245334936227602759680000 : Nat) := by decide +kernel
  have hInt79 : (-166039612858 : Int) * 12987161233245334936227602759680000 ≤ (-1961219116566982036241093304290357 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-1961219116566982036241093304290357 : Int) * 1099511627776 < ((-166039612858 : Int)+1) * 12987161233245334936227602759680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F00AtanValue.lo))) = N3.frac (-166039612858) 1099511627776 := root129_rdn_cert (-166039612858 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (50731098567364589594639073280000 : Nat) := by decide +kernel
  have hInt83 : ((-166039612855 : Int)-1) * 50731098567364589594639073280000 < (-7661012173996145258156493185503 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-7661012173996145258156493185503 : Int) * 1099511627776 ≤ (-166039612855 : Int) * 50731098567364589594639073280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F00AtanValue.hi))) = N3.frac (-166039612855) 1099511627776 := root129_rup_cert (-166039612855 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G026082F00.g.lo = N3.frac (-83019806429) (549755813888) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-166039612858 : Int) * 549755813888 = (-83019806429 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F00AtanValue.lo))) = q11EdgeS005G026082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G026082F00.g.hi = N3.frac (-166039612855) (1099511627776) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-166039612855 : Int) * 1099511627776 = (-166039612855 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G026082Y * q11EdgeS005G026082F00AtanValue.hi))) = q11EdgeS005G026082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G026082F00.l.lo = N3.frac (-69603809537) (1099511627776) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-69603809537 : Int) * 1099511627776 = (-69603809537 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.lo) = q11EdgeS005G026082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G026082F00.l.hi = N3.frac (-271889881) (4294967296) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-271889881 : Int) * 4294967296 = (-271889881 : Int) * 4294967296 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G026082F00LogValue.hi) = q11EdgeS005G026082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G026082F00.a.lo = N3.frac (793863093797) (1099511627776) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (793863093797 : Int) * 1099511627776 = (793863093797 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G026082F00AtanValue.lo = q11EdgeS005G026082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G026082F00.a.hi = N3.frac (793863093799) (1099511627776) := by simp only [q11EdgeS005G026082F00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (793863093799 : Int) * 1099511627776 = (793863093799 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G026082F00AtanValue.hi = q11EdgeS005G026082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G026082F00_exact : edge (q11EdgeS005G026082X + frequencyEdge 0) q11EdgeS005G026082Y = q11EdgeS005G026082F00 := by
  rw [q11EdgeS005G026082F00U_exact]
  exact q11EdgeS005G026082F00AtU_exact

end Li2Lean.P0.Q11Data
end
