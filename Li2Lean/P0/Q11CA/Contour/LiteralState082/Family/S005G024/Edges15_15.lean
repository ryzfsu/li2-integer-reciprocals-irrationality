/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G024.Coordinates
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

def q11EdgeS005G024082E2U : Rat := ((-65192603051556309600631 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082E2LogArgument : Rat := ((5069842353540650280134906224622116222715598161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082E2AtanArgument : Rat := ((-65192603051556309600631 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082E2U_exact : q11EdgeS005G024082X - 2 = q11EdgeS005G024082E2U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 1 - (2 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (-65192603051556309600631 : Int) * 36264348921754399405000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X - (2 : Rat)) = N3.frac (-65192603051556309600631) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082E2U = N3.frac (-65192603051556309600631) (36264348921754399405000) := by simp only [q11EdgeS005G024082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-65192603051556309600631 : Int) * 36264348921754399405000 = (-65192603051556309600631 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X - (2 : Rat)) = q11EdgeS005G024082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082E2LogArgument_exact : q11EdgeS005G024082E2U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082E2LogArgument := by
  have hBridge1 : q11EdgeS005G024082E2U = N3.frac (-65192603051556309600631) (36264348921754399405000) := by simp only [q11EdgeS005G024082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65192603051556309600631 : Int) * (-65192603051556309600631 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (4250075492637789050536103724622116222715598161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E2U * q11EdgeS005G024082E2U) = N3.frac (4250075492637789050536103724622116222715598161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2U ^ 2) = (q11EdgeS005G024082E2U * q11EdgeS005G024082E2U) := pow_two q11EdgeS005G024082E2U
  have hBridge8 : (q11EdgeS005G024082E2U ^ 2) = N3.frac (4250075492637789050536103724622116222715598161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5726314210390000000 : Int) * (5726314210390000000 : Int) * (52604120108749978829559948098890574161 : Int) = (32790674436114449183952100000000000000 : Int) * 7252869784350879881 * 7252869784350879881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G024082Y * q11EdgeS005G024082Y) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G024082Y ^ 2) = (q11EdgeS005G024082Y * q11EdgeS005G024082Y) := pow_two q11EdgeS005G024082Y
  have hBridge16 : (q11EdgeS005G024082Y ^ 2) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := hBridge15.trans hBridge14
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((4250075492637789050536103724622116222715598161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (5069842353540650280134906224622116222715598161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082E2U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (5069842353540650280134906224622116222715598161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082E2LogArgument = N3.frac (5069842353540650280134906224622116222715598161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5069842353540650280134906224622116222715598161 : Int) * 1315103002718749470738998702472264354025000000 = (5069842353540650280134906224622116222715598161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082E2U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082E2AtanArgument_exact : q11EdgeS005G024082E2U / q11EdgeS005G024082Y = q11EdgeS005G024082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G024082E2U = N3.frac (-65192603051556309600631) (36264348921754399405000) := by simp only [q11EdgeS005G024082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65192603051556309600631 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (-65192603051556309600631 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E2U / q11EdgeS005G024082Y) = N3.frac (-65192603051556309600631) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082E2AtanArgument = N3.frac (-65192603051556309600631) (28631571051950000000000) := by simp only [q11EdgeS005G024082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-65192603051556309600631 : Int) * 28631571051950000000000 = (-65192603051556309600631 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082E2U / q11EdgeS005G024082Y) = q11EdgeS005G024082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082E2LogK : Int := 2
def q11EdgeS005G024082E2LogDown : Rat := ((529839735669 : Rat) / 549755813888)
def q11EdgeS005G024082E2LogUp : Rat := ((1059679471339 : Rat) / 1099511627776)
def q11EdgeS005G024082E2LogY : Rat := ((-19916078219 : Rat) / 1079595549557)
theorem q11EdgeS005G024082E2LogK_exact : logRed q11EdgeS005G024082E2LogArgument = q11EdgeS005G024082E2LogK := by
  have hBridge1 : q11EdgeS005G024082E2LogArgument = N3.frac (5069842353540650280134906224622116222715598161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (352653243730532111697651619906157706740051441 : Int) * 5069842353540650280134906224622116222715598161 + (-1359510507908792710748541345933044733700836489 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082E2LogArgument.num = (5069842353540650280134906224622116222715598161 : Int) ∧ q11EdgeS005G024082E2LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (352653243730532111697651619906157706740051441) (-1359510507908792710748541345933044733700836489) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 5069842353540650280134906224622116222715598161 := by decide +kernel
  have hInt6 : (5069842353540650280134906224622116222715598161 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5069842353540650280134906224622116222715598161 = 151 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hInt9 : (1315103002718749470738998702472264354025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1315103002718749470738998702472264354025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5260412010874997882955994809889057416100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5069842353540650280134906224622116222715598161 : Int) * 1 * (5260412010874997882955994809889057416100000000 : Int) = (5069842353540650280134906224622116222715598161 : Int) * 1315103002718749470738998702472264354025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082E2LogArgument / pow2z (2 : Int)) = N3.frac (5069842353540650280134906224622116222715598161) (5260412010874997882955994809889057416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (5260412010874997882955994809889057416100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (5069842353540650280134906224622116222715598161 : Int) * 3 ≤ (4 : Int) * 5260412010874997882955994809889057416100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (5260412010874997882955994809889057416100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 5260412010874997882955994809889057416100000000 ≤ (5069842353540650280134906224622116222715598161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 149 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5069842353540650280134906224622116222715598161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G024082E2LogDown_exact : rdn (q11EdgeS005G024082E2LogArgument / pow2z q11EdgeS005G024082E2LogK) = q11EdgeS005G024082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G024082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G024082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E2LogArgument = N3.frac (5069842353540650280134906224622116222715598161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5260412010874997882955994809889057416100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5069842353540650280134906224622116222715598161 : Int) * 1 * (5260412010874997882955994809889057416100000000 : Int) = (5069842353540650280134906224622116222715598161 : Int) * 1315103002718749470738998702472264354025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E2LogArgument / pow2z q11EdgeS005G024082E2LogK) = N3.frac (5069842353540650280134906224622116222715598161) (5260412010874997882955994809889057416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5260412010874997882955994809889057416100000000 : Nat) := by decide +kernel
  have hInt17 : (1059679471338 : Int) * 5260412010874997882955994809889057416100000000 ≤ (5069842353540650280134906224622116222715598161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5069842353540650280134906224622116222715598161 : Int) * 1099511627776 < ((1059679471338 : Int)+1) * 5260412010874997882955994809889057416100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082E2LogArgument / pow2z q11EdgeS005G024082E2LogK)) = N3.frac (1059679471338) 1099511627776 := root129_rdn_cert (1059679471338 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082E2LogDown = N3.frac (529839735669) (549755813888) := by simp only [q11EdgeS005G024082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1059679471338 : Int) * 549755813888 = (529839735669 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082E2LogArgument / pow2z q11EdgeS005G024082E2LogK)) = q11EdgeS005G024082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082E2LogUp_exact : rup (q11EdgeS005G024082E2LogArgument / pow2z q11EdgeS005G024082E2LogK) = q11EdgeS005G024082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G024082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G024082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E2LogArgument = N3.frac (5069842353540650280134906224622116222715598161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5260412010874997882955994809889057416100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5069842353540650280134906224622116222715598161 : Int) * 1 * (5260412010874997882955994809889057416100000000 : Int) = (5069842353540650280134906224622116222715598161 : Int) * 1315103002718749470738998702472264354025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E2LogArgument / pow2z q11EdgeS005G024082E2LogK) = N3.frac (5069842353540650280134906224622116222715598161) (5260412010874997882955994809889057416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5260412010874997882955994809889057416100000000 : Nat) := by decide +kernel
  have hInt17 : ((1059679471339 : Int)-1) * 5260412010874997882955994809889057416100000000 < (5069842353540650280134906224622116222715598161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5069842353540650280134906224622116222715598161 : Int) * 1099511627776 ≤ (1059679471339 : Int) * 5260412010874997882955994809889057416100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082E2LogArgument / pow2z q11EdgeS005G024082E2LogK)) = N3.frac (1059679471339) 1099511627776 := root129_rup_cert (1059679471339 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082E2LogUp = N3.frac (1059679471339) (1099511627776) := by simp only [q11EdgeS005G024082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1059679471339 : Int) * 1099511627776 = (1059679471339 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082E2LogArgument / pow2z q11EdgeS005G024082E2LogK)) = q11EdgeS005G024082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082E2LogY_exact : logCoordinate q11EdgeS005G024082E2LogDown = q11EdgeS005G024082E2LogY := by
  have hBridge1 : q11EdgeS005G024082E2LogDown = N3.frac (529839735669) (549755813888) := by simp only [q11EdgeS005G024082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((529839735669 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-19916078219 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082E2LogDown - (1 : Rat)) = N3.frac (-19916078219) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((529839735669 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1079595549557 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082E2LogDown + (1 : Rat)) = N3.frac (1079595549557) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-19916078219 : Int) * 549755813888 * (1079595549557 : Int) = (-19916078219 : Int) * 549755813888 * (1079595549557 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082E2LogDown - (1 : Rat)) / (q11EdgeS005G024082E2LogDown + (1 : Rat))) = N3.frac (-19916078219) (1079595549557) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082E2LogDown = ((q11EdgeS005G024082E2LogDown - (1 : Rat)) / (q11EdgeS005G024082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082E2LogDown = N3.frac (-19916078219) (1079595549557) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-19916078219 : Int) * 1079595549557 = (-19916078219 : Int) * 1079595549557 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082E2LogDown = q11EdgeS005G024082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082E2LogH0 : Rat := ((1064793345188469755798373059672813082947125276172833980097878473787629713900234985178261777815953789476088694350749575684116 : Rat) / 1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255)
def q11EdgeS005G024082E2LogH1 : Rat := ((304551905039500275372898936071382009137489028723153837144596723589928592228102761587004748792324901 : Rat) / 913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495)
def q11EdgeS005G024082E2LogH2 : Rat := ((156786004765516255739662297498796314525503604424037297871835908732857263776 : Rat) / 783739458395791123050904016615500831014559946297881515635511460032302493255)
def q11EdgeS005G024082E2LogH3 : Rat := ((19217481339719455425876684438168083938865180614025 : Rat) / 134486761880572520897846928675392504125131248730099)
def q11EdgeS005G024082E2LogH4 : Rat := ((12824361908400717207766388 : Rat) / 115387128511704803446728651)
def q11EdgeS005G024082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082E2LogP1 : Rat := ((396650171625326211961 : Rat) / 1165526550623280842896249)
def q11EdgeS005G024082E2LogP2 : Rat := ((157331358650400739201258662027493499465521 : Rat) / 1358452140207803241392393218943358627526578270001)
def q11EdgeS005G024082E2LogP3 : Rat := ((62405510410727204950238255247793859193378975310417025057296681 : Rat) / 1583312037163214390001826296192930971746585750096730334617194868752126249)
def q11EdgeS005G024082E2LogP4 : Rat := ((24753156414781027508496842765640857280336455996274780673050835698664603512667801441 : Rat) / 1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001)
def q11EdgeS005G024082E2LogP5 : Rat := ((9818343740191439023734124277131227392598474376141791796675181997123192579578211488577227163474627235801 : Rat) / 2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249)
def q11EdgeS005G024082E2LogP6 : Rat := ((3894447729623381560285122766732524642144146801151882986698077509053071717356937510064668738381384330786305520070959653615761 : Rat) / 2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001)
theorem q11EdgeS005G024082E2LogH6_exact : hsum (q11EdgeS005G024082E2LogY ^ 2) 6 0 = q11EdgeS005G024082E2LogH6 := by
  have hBridge1 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge8 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082E2LogH5_exact : hsum (q11EdgeS005G024082E2LogY ^ 2) 5 1 = q11EdgeS005G024082E2LogH5 := by
  have hBridge1 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge8 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (396650171625326211961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1165526550623280842896249 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH6)) = q11EdgeS005G024082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 5 0 q11EdgeS005G024082E2LogH6 q11EdgeS005G024082E2LogH5 q11EdgeS005G024082E2LogH6_exact hBridge32
theorem q11EdgeS005G024082E2LogH4_exact : hsum (q11EdgeS005G024082E2LogY ^ 2) 4 2 = q11EdgeS005G024082E2LogH4 := by
  have hBridge1 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge8 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E2LogH4 = N3.frac (12824361908400717207766388) (115387128511704803446728651) := by simp only [q11EdgeS005G024082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12820792056856089271858739 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (396650171625326211961 : Int) * (1 : Int) * (12820792056856089271858739 : Int) = (396650171625326211961 : Int) * 1165526550623280842896249 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH5) = N3.frac (396650171625326211961) (12820792056856089271858739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12820792056856089271858739 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (115387128511704803446728651 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12820792056856089271858739 + (396650171625326211961 : Int) * 9) * (115387128511704803446728651 : Int) = (12824361908400717207766388 : Int) * 9 * 12820792056856089271858739 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH5)) = N3.frac (12824361908400717207766388) (115387128511704803446728651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (115387128511704803446728651 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (115387128511704803446728651 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12824361908400717207766388 : Int) * 115387128511704803446728651 = (12824361908400717207766388 : Int) * 115387128511704803446728651 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH5)) = q11EdgeS005G024082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 4 1 q11EdgeS005G024082E2LogH5 q11EdgeS005G024082E2LogH4 q11EdgeS005G024082E2LogH5_exact hBridge32
theorem q11EdgeS005G024082E2LogH3_exact : hsum (q11EdgeS005G024082E2LogY ^ 2) 3 3 = q11EdgeS005G024082E2LogH3 := by
  have hBridge1 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge8 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E2LogH3 = N3.frac (19217481339719455425876684438168083938865180614025) (134486761880572520897846928675392504125131248730099) := by simp only [q11EdgeS005G024082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E2LogH4 = N3.frac (12824361908400717207766388) (115387128511704803446728651) := by simp only [q11EdgeS005G024082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (115387128511704803446728651 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (134486761880572520897846928675392504125131248730099 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (396650171625326211961 : Int) * (12824361908400717207766388 : Int) * (134486761880572520897846928675392504125131248730099 : Int) = (5086785351952440469980341683440492417859366868 : Int) * 1165526550623280842896249 * 115387128511704803446728651 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH4) = N3.frac (5086785351952440469980341683440492417859366868) (134486761880572520897846928675392504125131248730099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (134486761880572520897846928675392504125131248730099 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (134486761880572520897846928675392504125131248730099 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 134486761880572520897846928675392504125131248730099 + (5086785351952440469980341683440492417859366868 : Int) * 7) * (134486761880572520897846928675392504125131248730099 : Int) = (19217481339719455425876684438168083938865180614025 : Int) * 7 * 134486761880572520897846928675392504125131248730099 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH4)) = N3.frac (19217481339719455425876684438168083938865180614025) (134486761880572520897846928675392504125131248730099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134486761880572520897846928675392504125131248730099 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (134486761880572520897846928675392504125131248730099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19217481339719455425876684438168083938865180614025 : Int) * 134486761880572520897846928675392504125131248730099 = (19217481339719455425876684438168083938865180614025 : Int) * 134486761880572520897846928675392504125131248730099 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH4)) = q11EdgeS005G024082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 3 2 q11EdgeS005G024082E2LogH4 q11EdgeS005G024082E2LogH3 q11EdgeS005G024082E2LogH4_exact hBridge32
theorem q11EdgeS005G024082E2LogH2_exact : hsum (q11EdgeS005G024082E2LogY ^ 2) 2 4 = q11EdgeS005G024082E2LogH2 := by
  have hBridge1 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge8 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E2LogH2 = N3.frac (156786004765516255739662297498796314525503604424037297871835908732857263776) (783739458395791123050904016615500831014559946297881515635511460032302493255) := by simp only [q11EdgeS005G024082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E2LogH3 = N3.frac (19217481339719455425876684438168083938865180614025) (134486761880572520897846928675392504125131248730099) := by simp only [q11EdgeS005G024082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (134486761880572520897846928675392504125131248730099 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (156747891679158224610180803323100166202911989259576303127102292006460498651 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (396650171625326211961 : Int) * (19217481339719455425876684438168083938865180614025 : Int) * (156747891679158224610180803323100166202911989259576303127102292006460498651 : Int) = (7622617271606225896298835139229664518323032892198948946723345279353025 : Int) * 1165526550623280842896249 * 134486761880572520897846928675392504125131248730099 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH3) = N3.frac (7622617271606225896298835139229664518323032892198948946723345279353025) (156747891679158224610180803323100166202911989259576303127102292006460498651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (156747891679158224610180803323100166202911989259576303127102292006460498651 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (783739458395791123050904016615500831014559946297881515635511460032302493255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 156747891679158224610180803323100166202911989259576303127102292006460498651 + (7622617271606225896298835139229664518323032892198948946723345279353025 : Int) * 5) * (783739458395791123050904016615500831014559946297881515635511460032302493255 : Int) = (156786004765516255739662297498796314525503604424037297871835908732857263776 : Int) * 5 * 156747891679158224610180803323100166202911989259576303127102292006460498651 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH3)) = N3.frac (156786004765516255739662297498796314525503604424037297871835908732857263776) (783739458395791123050904016615500831014559946297881515635511460032302493255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (783739458395791123050904016615500831014559946297881515635511460032302493255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (783739458395791123050904016615500831014559946297881515635511460032302493255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (156786004765516255739662297498796314525503604424037297871835908732857263776 : Int) * 783739458395791123050904016615500831014559946297881515635511460032302493255 = (156786004765516255739662297498796314525503604424037297871835908732857263776 : Int) * 783739458395791123050904016615500831014559946297881515635511460032302493255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH3)) = q11EdgeS005G024082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 2 3 q11EdgeS005G024082E2LogH3 q11EdgeS005G024082E2LogH2 q11EdgeS005G024082E2LogH3_exact hBridge32
theorem q11EdgeS005G024082E2LogH1_exact : hsum (q11EdgeS005G024082E2LogY ^ 2) 1 5 = q11EdgeS005G024082E2LogH1 := by
  have hBridge1 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge8 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E2LogH1 = N3.frac (304551905039500275372898936071382009137489028723153837144596723589928592228102761587004748792324901) (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495) := by simp only [q11EdgeS005G024082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E2LogH2 = N3.frac (156786004765516255739662297498796314525503604424037297871835908732857263776) (783739458395791123050904016615500831014559946297881515635511460032302493255) := by simp only [q11EdgeS005G024082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (783739458395791123050904016615500831014559946297881515635511460032302493255 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (396650171625326211961 : Int) * (156786004765516255739662297498796314525503604424037297871835908732857263776 : Int) * (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 : Int) = (62189195698691236190936356025401579131003332875251440791576693935201582671836257949149463224736 : Int) * 1165526550623280842896249 * 783739458395791123050904016615500831014559946297881515635511460032302493255 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH2) = N3.frac (62189195698691236190936356025401579131003332875251440791576693935201582671836257949149463224736) (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 + (62189195698691236190936356025401579131003332875251440791576693935201582671836257949149463224736 : Int) * 3) * (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 : Int) = (304551905039500275372898936071382009137489028723153837144596723589928592228102761587004748792324901 : Int) * 3 * 913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH2)) = N3.frac (304551905039500275372898936071382009137489028723153837144596723589928592228102761587004748792324901) (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (304551905039500275372898936071382009137489028723153837144596723589928592228102761587004748792324901 : Int) * 913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 = (304551905039500275372898936071382009137489028723153837144596723589928592228102761587004748792324901 : Int) * 913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH2)) = q11EdgeS005G024082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 1 4 q11EdgeS005G024082E2LogH2 q11EdgeS005G024082E2LogH1 q11EdgeS005G024082E2LogH2_exact hBridge32
theorem q11EdgeS005G024082E2LogH0_exact : hsum (q11EdgeS005G024082E2LogY ^ 2) 0 6 = q11EdgeS005G024082E2LogH0 := by
  have hBridge1 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge8 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E2LogH0 = N3.frac (1064793345188469755798373059672813082947125276172833980097878473787629713900234985178261777815953789476088694350749575684116) (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255) := by simp only [q11EdgeS005G024082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E2LogH1 = N3.frac (304551905039500275372898936071382009137489028723153837144596723589928592228102761587004748792324901) (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495) := by simp only [q11EdgeS005G024082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (396650171625326211961 : Int) * (304551905039500275372898936071382009137489028723153837144596723589928592228102761587004748792324901 : Int) * (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 : Int) = (120800565402737835105064345033783010543513000625774384329357355692677475766528047097542589739332495755630990812704340861 : Int) * 1165526550623280842896249 * 913469147531404752410123999146069822675074076170835757111415440687980171936292775987166797987300495 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH1) = N3.frac (120800565402737835105064345033783010543513000625774384329357355692677475766528047097542589739332495755630990812704340861) (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 + (120800565402737835105064345033783010543513000625774384329357355692677475766528047097542589739332495755630990812704340861 : Int) * 1) * (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 : Int) = (1064793345188469755798373059672813082947125276172833980097878473787629713900234985178261777815953789476088694350749575684116 : Int) * 1 * 1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH1)) = N3.frac (1064793345188469755798373059672813082947125276172833980097878473787629713900234985178261777815953789476088694350749575684116) (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1064793345188469755798373059672813082947125276172833980097878473787629713900234985178261777815953789476088694350749575684116 : Int) * 1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 = (1064793345188469755798373059672813082947125276172833980097878473787629713900234985178261777815953789476088694350749575684116 : Int) * 1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082E2LogY ^ 2) * q11EdgeS005G024082E2LogH1)) = q11EdgeS005G024082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 0 5 q11EdgeS005G024082E2LogH1 q11EdgeS005G024082E2LogH0 q11EdgeS005G024082E2LogH1_exact hBridge32
theorem q11EdgeS005G024082E2LogP0_exact : (q11EdgeS005G024082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082E2LogP0 := by
  have hBridge1 : q11EdgeS005G024082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082E2LogP1_exact : (q11EdgeS005G024082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082E2LogP1 := by
  have hBridge1 : q11EdgeS005G024082E2LogP1 = N3.frac (396650171625326211961) (1165526550623280842896249) := by simp only [q11EdgeS005G024082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge10 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (396650171625326211961 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1 * 1165526550623280842896249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E2LogP0 * (q11EdgeS005G024082E2LogY ^ 2)) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (396650171625326211961 : Int) * 1165526550623280842896249 = (396650171625326211961 : Int) * 1165526550623280842896249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E2LogP0 * (q11EdgeS005G024082E2LogY ^ 2)) = q11EdgeS005G024082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 0 q11EdgeS005G024082E2LogP0 q11EdgeS005G024082E2LogP1 q11EdgeS005G024082E2LogP0_exact hBridge19
theorem q11EdgeS005G024082E2LogP2_exact : (q11EdgeS005G024082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082E2LogP2 := by
  have hBridge1 : q11EdgeS005G024082E2LogP2 = N3.frac (157331358650400739201258662027493499465521) (1358452140207803241392393218943358627526578270001) := by simp only [q11EdgeS005G024082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E2LogP1 = N3.frac (396650171625326211961) (1165526550623280842896249) := by simp only [q11EdgeS005G024082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge10 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge9.trans hBridge8
  have hInt11 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1358452140207803241392393218943358627526578270001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (396650171625326211961 : Int) * (396650171625326211961 : Int) * (1358452140207803241392393218943358627526578270001 : Int) = (157331358650400739201258662027493499465521 : Int) * 1165526550623280842896249 * 1165526550623280842896249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E2LogP1 * (q11EdgeS005G024082E2LogY ^ 2)) = N3.frac (157331358650400739201258662027493499465521) (1358452140207803241392393218943358627526578270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1358452140207803241392393218943358627526578270001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1358452140207803241392393218943358627526578270001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (157331358650400739201258662027493499465521 : Int) * 1358452140207803241392393218943358627526578270001 = (157331358650400739201258662027493499465521 : Int) * 1358452140207803241392393218943358627526578270001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E2LogP1 * (q11EdgeS005G024082E2LogY ^ 2)) = q11EdgeS005G024082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 1 q11EdgeS005G024082E2LogP1 q11EdgeS005G024082E2LogP2 q11EdgeS005G024082E2LogP1_exact hBridge19
theorem q11EdgeS005G024082E2LogP3_exact : (q11EdgeS005G024082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082E2LogP3 := by
  have hBridge1 : q11EdgeS005G024082E2LogP3 = N3.frac (62405510410727204950238255247793859193378975310417025057296681) (1583312037163214390001826296192930971746585750096730334617194868752126249) := by simp only [q11EdgeS005G024082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E2LogP2 = N3.frac (157331358650400739201258662027493499465521) (1358452140207803241392393218943358627526578270001) := by simp only [q11EdgeS005G024082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge10 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge9.trans hBridge8
  have hInt11 : (1358452140207803241392393218943358627526578270001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1583312037163214390001826296192930971746585750096730334617194868752126249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (157331358650400739201258662027493499465521 : Int) * (396650171625326211961 : Int) * (1583312037163214390001826296192930971746585750096730334617194868752126249 : Int) = (62405510410727204950238255247793859193378975310417025057296681 : Int) * 1358452140207803241392393218943358627526578270001 * 1165526550623280842896249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E2LogP2 * (q11EdgeS005G024082E2LogY ^ 2)) = N3.frac (62405510410727204950238255247793859193378975310417025057296681) (1583312037163214390001826296192930971746585750096730334617194868752126249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1583312037163214390001826296192930971746585750096730334617194868752126249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1583312037163214390001826296192930971746585750096730334617194868752126249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (62405510410727204950238255247793859193378975310417025057296681 : Int) * 1583312037163214390001826296192930971746585750096730334617194868752126249 = (62405510410727204950238255247793859193378975310417025057296681 : Int) * 1583312037163214390001826296192930971746585750096730334617194868752126249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E2LogP2 * (q11EdgeS005G024082E2LogY ^ 2)) = q11EdgeS005G024082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 2 q11EdgeS005G024082E2LogP2 q11EdgeS005G024082E2LogP3 q11EdgeS005G024082E2LogP2_exact hBridge19
theorem q11EdgeS005G024082E2LogP4_exact : (q11EdgeS005G024082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082E2LogP4 := by
  have hBridge1 : q11EdgeS005G024082E2LogP4 = N3.frac (24753156414781027508496842765640857280336455996274780673050835698664603512667801441) (1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001) := by simp only [q11EdgeS005G024082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E2LogP3 = N3.frac (62405510410727204950238255247793859193378975310417025057296681) (1583312037163214390001826296192930971746585750096730334617194868752126249) := by simp only [q11EdgeS005G024082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge10 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge9.trans hBridge8
  have hInt11 : (1583312037163214390001826296192930971746585750096730334617194868752126249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (62405510410727204950238255247793859193378975310417025057296681 : Int) * (396650171625326211961 : Int) * (1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001 : Int) = (24753156414781027508496842765640857280336455996274780673050835698664603512667801441 : Int) * 1583312037163214390001826296192930971746585750096730334617194868752126249 * 1165526550623280842896249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E2LogP3 * (q11EdgeS005G024082E2LogY ^ 2)) = N3.frac (24753156414781027508496842765640857280336455996274780673050835698664603512667801441) (1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (24753156414781027508496842765640857280336455996274780673050835698664603512667801441 : Int) * 1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001 = (24753156414781027508496842765640857280336455996274780673050835698664603512667801441 : Int) * 1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E2LogP3 * (q11EdgeS005G024082E2LogY ^ 2)) = q11EdgeS005G024082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 3 q11EdgeS005G024082E2LogP3 q11EdgeS005G024082E2LogP4 q11EdgeS005G024082E2LogP3_exact hBridge19
theorem q11EdgeS005G024082E2LogP5_exact : (q11EdgeS005G024082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082E2LogP5 := by
  have hBridge1 : q11EdgeS005G024082E2LogP5 = N3.frac (9818343740191439023734124277131227392598474376141791796675181997123192579578211488577227163474627235801) (2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249) := by simp only [q11EdgeS005G024082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E2LogP4 = N3.frac (24753156414781027508496842765640857280336455996274780673050835698664603512667801441) (1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001) := by simp only [q11EdgeS005G024082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge10 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge9.trans hBridge8
  have hInt11 : (1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24753156414781027508496842765640857280336455996274780673050835698664603512667801441 : Int) * (396650171625326211961 : Int) * (2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249 : Int) = (9818343740191439023734124277131227392598474376141791796675181997123192579578211488577227163474627235801 : Int) * 1845392217235161115980048483123373379141563790244112640629122102399959943305641971691246056540001 * 1165526550623280842896249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E2LogP4 * (q11EdgeS005G024082E2LogY ^ 2)) = N3.frac (9818343740191439023734124277131227392598474376141791796675181997123192579578211488577227163474627235801) (2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9818343740191439023734124277131227392598474376141791796675181997123192579578211488577227163474627235801 : Int) * 2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249 = (9818343740191439023734124277131227392598474376141791796675181997123192579578211488577227163474627235801 : Int) * 2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E2LogP4 * (q11EdgeS005G024082E2LogY ^ 2)) = q11EdgeS005G024082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 4 q11EdgeS005G024082E2LogP4 q11EdgeS005G024082E2LogP5 q11EdgeS005G024082E2LogP4_exact hBridge19
theorem q11EdgeS005G024082E2LogP6_exact : (q11EdgeS005G024082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082E2LogP6 := by
  have hBridge1 : q11EdgeS005G024082E2LogP6 = N3.frac (3894447729623381560285122766732524642144146801151882986698077509053071717356937510064668738381384330786305520070959653615761) (2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001) := by simp only [q11EdgeS005G024082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E2LogP5 = N3.frac (9818343740191439023734124277131227392598474376141791796675181997123192579578211488577227163474627235801) (2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249) := by simp only [q11EdgeS005G024082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge10 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge9.trans hBridge8
  have hInt11 : (2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9818343740191439023734124277131227392598474376141791796675181997123192579578211488577227163474627235801 : Int) * (396650171625326211961 : Int) * (2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001 : Int) = (3894447729623381560285122766732524642144146801151882986698077509053071717356937510064668738381384330786305520070959653615761 : Int) * 2150853625501145490834884839046018787750670228630723647906159831175630376615087792184170172174170620162289016888761356249 * 1165526550623280842896249 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E2LogP5 * (q11EdgeS005G024082E2LogY ^ 2)) = N3.frac (3894447729623381560285122766732524642144146801151882986698077509053071717356937510064668738381384330786305520070959653615761) (2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3894447729623381560285122766732524642144146801151882986698077509053071717356937510064668738381384330786305520070959653615761 : Int) * 2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001 = (3894447729623381560285122766732524642144146801151882986698077509053071717356937510064668738381384330786305520070959653615761 : Int) * 2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E2LogP5 * (q11EdgeS005G024082E2LogY ^ 2)) = q11EdgeS005G024082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2LogY ^ 2) 5 q11EdgeS005G024082E2LogP5 q11EdgeS005G024082E2LogP6 q11EdgeS005G024082E2LogP5_exact hBridge19
def q11EdgeS005G024082E2LogPositive : QI := ⟨((741837598881 : Rat) / 549755813888), ((370918799441 : Rat) / 274877906944)⟩
theorem q11EdgeS005G024082E2LogPositive_exact : logPos q11EdgeS005G024082E2LogArgument q11EdgeS005G024082E2LogK = q11EdgeS005G024082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082E2LogArgument q11EdgeS005G024082E2LogK q11EdgeS005G024082E2LogDown q11EdgeS005G024082E2LogUp q11EdgeS005G024082E2LogY q11EdgeS005G024082E2LogH0 q11EdgeS005G024082E2LogP6 q11EdgeS005G024082E2LogPositive
    q11EdgeS005G024082E2LogDown_exact q11EdgeS005G024082E2LogUp_exact q11EdgeS005G024082E2LogY_exact q11EdgeS005G024082E2LogH0_exact q11EdgeS005G024082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E2LogDown = N3.frac (529839735669) (549755813888) := by simp only [q11EdgeS005G024082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082E2LogUp = N3.frac (1059679471339) (1099511627776) := by simp only [q11EdgeS005G024082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082E2LogY = N3.frac (-19916078219) (1079595549557) := by simp only [q11EdgeS005G024082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082E2LogH0 = N3.frac (1064793345188469755798373059672813082947125276172833980097878473787629713900234985178261777815953789476088694350749575684116) (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255) := by simp only [q11EdgeS005G024082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082E2LogP6 = N3.frac (3894447729623381560285122766732524642144146801151882986698077509053071717356937510064668738381384330786305520070959653615761) (2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001) := by simp only [q11EdgeS005G024082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (529839735669 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1079595549557 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-19916078219 : Int) * 1 < (0 : Int) * 1079595549557 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G024082E2LogY) = N3.frac (19916078219) (1079595549557) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-19916078219) (1079595549557))
  have hInt18 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-19916078219 : Int) * (1064793345188469755798373059672813082947125276172833980097878473787629713900234985178261777815953789476088694350749575684116 : Int) * (1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035 : Int) = (-21206507549844230953396226649386099907741482041450138510530436959910774576645671527290567225440534657295241466871111970605914691869404 : Int) * 1079595549557 * 1064672544623067017963267995327779299936581763172208205713549116431937036424468457131164235226214456980333063359936871343255 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0) = N3.frac (-21206507549844230953396226649386099907741482041450138510530436959910774576645671527290567225440534657295241466871111970605914691869404) (1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-21206507549844230953396226649386099907741482041450138510530436959910774576645671527290567225440534657295241466871111970605914691869404 : Int) * (1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035 : Int) = (-42413015099688461906792453298772199815482964082900277021060873919821549153291343054581134450881069314590482933742223941211829383738808 : Int) * 1 * 1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0)) = N3.frac (-42413015099688461906792453298772199815482964082900277021060873919821549153291343054581134450881069314590482933742223941211829383738808) (1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2706413260071964073793744741482735115563135670491912106893614166147207380494517022991942145227527231523258387420636424842133810660387638607404789988474719557 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (19916078219 : Int) * (3894447729623381560285122766732524642144146801151882986698077509053071717356937510064668738381384330786305520070959653615761 : Int) * (2706413260071964073793744741482735115563135670491912106893614166147207380494517022991942145227527231523258387420636424842133810660387638607404789988474719557 : Int) = (77562125602986230565920768964262651824287811564759540862214248207225656945097427392743042341927697785441030511764706891804642247209659 : Int) * 1079595549557 * 2506877007025927985629646990594458019391132700650890876015521575855035192205356545920289403814433504670385525384591676565828678507474158434810001 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) = N3.frac (77562125602986230565920768964262651824287811564759540862214248207225656945097427392743042341927697785441030511764706891804642247209659) (2706413260071964073793744741482735115563135670491912106893614166147207380494517022991942145227527231523258387420636424842133810660387638607404789988474719557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1079595549557 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-19916078219 : Int) * (-19916078219 : Int) * (1165526550623280842896249 : Int) = (396650171625326211961 : Int) * 1079595549557 * 1079595549557 := by decide +kernel
  have hBridge37 : (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) = N3.frac (396650171625326211961) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G024082E2LogY ^ 2) = (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogY) := pow_two q11EdgeS005G024082E2LogY
  have hBridge39 : (q11EdgeS005G024082E2LogY ^ 2) = N3.frac (396650171625326211961) (1165526550623280842896249) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1165526550623280842896249 - (396650171625326211961 : Int) * 1) * (1165526550623280842896249 : Int) = (1165129900451655516684288 : Int) * 1 * 1165526550623280842896249 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2)) = N3.frac (1165129900451655516684288) (1165526550623280842896249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2706413260071964073793744741482735115563135670491912106893614166147207380494517022991942145227527231523258387420636424842133810660387638607404789988474719557 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1165526550623280842896249 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (2705492217746911474058975883428664683650848618857097821815440472237532781892981277315752845779768232814164967284678322910358820188588589260161551860271939584 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1165129900451655516684288 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (77562125602986230565920768964262651824287811564759540862214248207225656945097427392743042341927697785441030511764706891804642247209659 : Int) * 1165526550623280842896249 * (2705492217746911474058975883428664683650848618857097821815440472237532781892981277315752845779768232814164967284678322910358820188588589260161551860271939584 : Int) = (77562125602986230565920768964262651824287811564759540862214248207225656945097427392743042341927697785441030511764706891804642247209659 : Int) * 2706413260071964073793744741482735115563135670491912106893614166147207380494517022991942145227527231523258387420636424842133810660387638607404789988474719557 * (1165129900451655516684288 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2))) = N3.frac (77562125602986230565920768964262651824287811564759540862214248207225656945097427392743042341927697785441030511764706891804642247209659) (2705492217746911474058975883428664683650848618857097821815440472237532781892981277315752845779768232814164967284678322910358820188588589260161551860271939584) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2705492217746911474058975883428664683650848618857097821815440472237532781892981277315752845779768232814164967284678322910358820188588589260161551860271939584 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1352746108873455737029487941714332341825424309428548910907720236118766390946490638657876422889884116407082483642339161455179410094294294630080775930135969792 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (77562125602986230565920768964262651824287811564759540862214248207225656945097427392743042341927697785441030511764706891804642247209659 : Int) * (1352746108873455737029487941714332341825424309428548910907720236118766390946490638657876422889884116407082483642339161455179410094294294630080775930135969792 : Int) = (77562125602986230565920768964262651824287811564759540862214248207225656945097427392743042341927697785441030511764706891804642247209659 : Int) * 1 * 2705492217746911474058975883428664683650848618857097821815440472237532781892981277315752845779768232814164967284678322910358820188588589260161551860271939584 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2)))) = N3.frac (77562125602986230565920768964262651824287811564759540862214248207225656945097427392743042341927697785441030511764706891804642247209659) (1352746108873455737029487941714332341825424309428548910907720236118766390946490638657876422889884116407082483642339161455179410094294294630080775930135969792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G024082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G024082E2LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G024082E2LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G024082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1059679471339 : Int) * 549755813888 - (529839735669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G024082E2LogUp - q11EdgeS005G024082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1059679471338 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (529839735669 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (1059679471338 : Int) = (1 : Int) * 1099511627776 * (529839735669 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082E2LogUp - q11EdgeS005G024082E2LogDown) / q11EdgeS005G024082E2LogDown) = N3.frac (1) (1059679471338) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1352746108873455737029487941714332341825424309428548910907720236118766390946490638657876422889884116407082483642339161455179410094294294630080775930135969792 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-42413015099688461906792453298772199815482964082900277021060873919821549153291343054581134450881069314590482933742223941211829383738808 : Int) * 1352746108873455737029487941714332341825424309428548910907720236118766390946490638657876422889884116407082483642339161455179410094294294630080775930135969792 - (77562125602986230565920768964262651824287811564759540862214248207225656945097427392743042341927697785441030511764706891804642247209659 : Int) * 1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035) * (74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560 : Int) = (-2745370670053032216759999328633021515716222239550839194457555376578514342673814834076165444315252591996220826694384915804464534434415969604586679868307056173 : Int) * 1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035 * 1352746108873455737029487941714332341825424309428548910907720236118766390946490638657876422889884116407082483642339161455179410094294294630080775930135969792 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2))))) = N3.frac (-2745370670053032216759999328633021515716222239550839194457555376578514342673814834076165444315252591996220826694384915804464534434415969604586679868307056173) (74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G024082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-2745370670053032216759999328633021515716222239550839194457555376578514342673814834076165444315252591996220826694384915804464534434415969604586679868307056173 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560) * (7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000 : Int) = (9574543569721694977305042275306953878095322554115586034262355115194640958550334558318284726828151447458101997589771398939946907249605726212726561150639459240367507496538979 : Int) * 74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2))))) + ((q11EdgeS005G024082E2LogK : Rat) * L2.lo)) = N3.frac (9574543569721694977305042275306953878095322554115586034262355115194640958550334558318284726828151447458101997589771398939946907249605726212726561150639459240367507496538979) (7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1352746108873455737029487941714332341825424309428548910907720236118766390946490638657876422889884116407082483642339161455179410094294294630080775930135969792 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (8266781776448896170735759643809808755599815224285576677769401442948016833561887236242578139882625155821059622258739320003874172798465133850493630684164259840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-42413015099688461906792453298772199815482964082900277021060873919821549153291343054581134450881069314590482933742223941211829383738808 : Int) * 1352746108873455737029487941714332341825424309428548910907720236118766390946490638657876422889884116407082483642339161455179410094294294630080775930135969792 + (77562125602986230565920768964262651824287811564759540862214248207225656945097427392743042341927697785441030511764706891804642247209659 : Int) * 1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035) * (8266781776448896170735759643809808755599815224285576677769401442948016833561887236242578139882625155821059622258739320003874172798465133850493630684164259840 : Int) = (-305041185561448024083496388312965892261552328329418922528542635256265643686552362974818958005699097220335454670752541005340669008680205760720907691234888187 : Int) * 1149415740910589642676895502255563601663442723859964141476543965675248843824695950298131148160268614896421008278968347514648586510188035 * 1352746108873455737029487941714332341825424309428548910907720236118766390946490638657876422889884116407082483642339161455179410094294294630080775930135969792 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2))))) = N3.frac (-305041185561448024083496388312965892261552328329418922528542635256265643686552362974818958005699097220335454670752541005340669008680205760720907691234888187) (8266781776448896170735759643809808755599815224285576677769401442948016833561887236242578139882625155821059622258739320003874172798465133850493630684164259840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8266781776448896170735759643809808755599815224285576677769401442948016833561887236242578139882625155821059622258739320003874172798465133850493630684164259840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1059679471338 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-305041185561448024083496388312965892261552328329418922528542635256265643686552362974818958005699097220335454670752541005340669008680205760720907691234888187 : Int) * 1059679471338 + (1 : Int) * 8266781776448896170735759643809808755599815224285576677769401442948016833561887236242578139882625155821059622258739320003874172798465133850493630684164259840) * (74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560 : Int) = (-2745370669982821329402580856233601943036678298563810904388916359135731614744392204147395430390148909916106604675985716578654262184687845659908480244964612563 : Int) * 8266781776448896170735759643809808755599815224285576677769401442948016833561887236242578139882625155821059622258739320003874172798465133850493630684164259840 * 1059679471338 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2))))) + ((q11EdgeS005G024082E2LogUp - q11EdgeS005G024082E2LogDown) / q11EdgeS005G024082E2LogDown)) = N3.frac (-2745370669982821329402580856233601943036678298563810904388916359135731614744392204147395430390148909916106604675985716578654262184687845659908480244964612563) (74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G024082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-2745370669982821329402580856233601943036678298563810904388916359135731614744392204147395430390148909916106604675985716578654262184687845659908480244964612563 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560) * (7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000 : Int) = (9574543569728390809319719374952139320424041465722909189443232389849022053304484172261559636508443353083681891516037730806267454873276822223387489374603656019552696300432541 : Int) * 74401035988040065536621836794288278800398337018570190099924612986532151502056985126183203258943626402389536600328653880034867555186186204654442676157478338560 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2))))) + ((q11EdgeS005G024082E2LogUp - q11EdgeS005G024082E2LogDown) / q11EdgeS005G024082E2LogDown)) + ((q11EdgeS005G024082E2LogK : Rat) * L2.hi)) = N3.frac (9574543569728390809319719374952139320424041465722909189443232389849022053304484172261559636508443353083681891516037730806267454873276822223387489374603656019552696300432541) (7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1483675197762 : Int) * 7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000 ≤ (9574543569721694977305042275306953878095322554115586034262355115194640958550334558318284726828151447458101997589771398939946907249605726212726561150639459240367507496538979 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (9574543569721694977305042275306953878095322554115586034262355115194640958550334558318284726828151447458101997589771398939946907249605726212726561150639459240367507496538979 : Int) * 1099511627776 < ((1483675197762 : Int)+1) * 7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2))))) + ((q11EdgeS005G024082E2LogK : Rat) * L2.lo))) = N3.frac (1483675197762) 1099511627776 := root129_rdn_cert (1483675197762 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1483675197764 : Int)-1) * 7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000 < (9574543569728390809319719374952139320424041465722909189443232389849022053304484172261559636508443353083681891516037730806267454873276822223387489374603656019552696300432541 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (9574543569728390809319719374952139320424041465722909189443232389849022053304484172261559636508443353083681891516037730806267454873276822223387489374603656019552696300432541 : Int) * 1099511627776 ≤ (1483675197764 : Int) * 7095435713581091455137427977970912818946679784638422975532971666959014082151125443094559026617396011580423030884614360812651401060694332566684978118656000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2))))) + ((q11EdgeS005G024082E2LogUp - q11EdgeS005G024082E2LogDown) / q11EdgeS005G024082E2LogDown)) + ((q11EdgeS005G024082E2LogK : Rat) * L2.hi))) = N3.frac (1483675197764) 1099511627776 := root129_rup_cert (1483675197764 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G024082E2LogPositive.lo = N3.frac (741837598881) (549755813888) := by simp only [q11EdgeS005G024082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G024082E2LogPositive.hi = N3.frac (370918799441) (274877906944) := by simp only [q11EdgeS005G024082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1483675197762 : Int) * 549755813888 = (741837598881 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2))))) + ((q11EdgeS005G024082E2LogK : Rat) * L2.lo))) = q11EdgeS005G024082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1483675197764 : Int) * 274877906944 = (370918799441 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G024082E2LogY * q11EdgeS005G024082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082E2LogY) * q11EdgeS005G024082E2LogP6) / ((1 : Rat) - (q11EdgeS005G024082E2LogY ^ 2))))) + ((q11EdgeS005G024082E2LogUp - q11EdgeS005G024082E2LogDown) / q11EdgeS005G024082E2LogDown)) + ((q11EdgeS005G024082E2LogK : Rat) * L2.hi))) = q11EdgeS005G024082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G024082E2LogValue : QI := ⟨((741837598881 : Rat) / 549755813888), ((370918799441 : Rat) / 274877906944)⟩
theorem q11EdgeS005G024082E2LogValue_exact : logI q11EdgeS005G024082E2LogArgument = q11EdgeS005G024082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082E2LogArgument q11EdgeS005G024082E2LogK q11EdgeS005G024082E2LogPositive q11EdgeS005G024082E2LogValue q11EdgeS005G024082E2LogK_exact q11EdgeS005G024082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E2LogArgument = N3.frac (5069842353540650280134906224622116222715598161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (5069842353540650280134906224622116222715598161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082E2LogPositive.lo = N3.frac (741837598881) (549755813888) := by simp only [q11EdgeS005G024082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082E2LogPositive.hi = N3.frac (370918799441) (274877906944) := by simp only [q11EdgeS005G024082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082E2LogValue.lo = N3.frac (741837598881) (549755813888) := by simp only [q11EdgeS005G024082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082E2LogValue.hi = N3.frac (370918799441) (274877906944) := by simp only [q11EdgeS005G024082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (741837598881 : Int) * 549755813888 = (741837598881 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082E2LogPositive.lo = q11EdgeS005G024082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (370918799441 : Int) * 274877906944 = (370918799441 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082E2LogPositive.hi = q11EdgeS005G024082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082E2AtanMagnitude : Rat := ((65192603051556309600631 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082E2AtanReduced : Rat := ((28631571051950000000000 : Rat) / 65192603051556309600631)
def q11EdgeS005G024082E2AtanRatio : Rat := ((-7929460947656309600631 : Rat) / 159016777155062619201262)
def q11EdgeS005G024082E2AtanDown : Rat := ((-27413882579 : Rat) / 549755813888)
def q11EdgeS005G024082E2AtanUp : Rat := ((-54827765157 : Rat) / 1099511627776)
def q11EdgeS005G024082E2AtanIndex : Nat := 2
theorem q11EdgeS005G024082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082E2AtanArgument = q11EdgeS005G024082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082E2AtanArgument = N3.frac (-65192603051556309600631) (28631571051950000000000) := by simp only [q11EdgeS005G024082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-65192603051556309600631 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G024082E2AtanArgument) = N3.frac (65192603051556309600631) (28631571051950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-65192603051556309600631) (28631571051950000000000))
  have hBridge8 : q11EdgeS005G024082E2AtanMagnitude = N3.frac (65192603051556309600631) (28631571051950000000000) := by simp only [q11EdgeS005G024082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (65192603051556309600631 : Int) * 28631571051950000000000 = (65192603051556309600631 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G024082E2AtanArgument) = q11EdgeS005G024082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G024082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082E2AtanMagnitude = q11EdgeS005G024082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G024082E2AtanMagnitude = N3.frac (65192603051556309600631) (28631571051950000000000) := by simp only [q11EdgeS005G024082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 28631571051950000000000 < (65192603051556309600631 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G024082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (65192603051556309600631 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (65192603051556309600631 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 28631571051950000000000 * (65192603051556309600631 : Int) = (28631571051950000000000 : Int) * 1 * (65192603051556309600631 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G024082E2AtanMagnitude) = N3.frac (28631571051950000000000) (65192603051556309600631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G024082E2AtanReduced = N3.frac (28631571051950000000000) (65192603051556309600631) := by simp only [q11EdgeS005G024082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (65192603051556309600631 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (65192603051556309600631 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (28631571051950000000000 : Int) * 65192603051556309600631 = (28631571051950000000000 : Int) * 65192603051556309600631 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G024082E2AtanMagnitude) = q11EdgeS005G024082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G024082E2AtanIndex_exact : atIdx q11EdgeS005G024082E2AtanReduced = q11EdgeS005G024082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G024082E2AtanReduced = N3.frac (28631571051950000000000) (65192603051556309600631) := by simp only [q11EdgeS005G024082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (65192603051556309600631 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 65192603051556309600631 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (65192603051556309600631 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 65192603051556309600631 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (65192603051556309600631 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (28631571051950000000000 : Int) * 8 < (5 : Int) * 65192603051556309600631 := by decide +kernel
  have hBridge37 : q11EdgeS005G024082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G024082E2AtanIndex]
theorem q11EdgeS005G024082E2AtanRatio_exact : (q11EdgeS005G024082E2AtanReduced - (q11EdgeS005G024082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082E2AtanReduced * ((q11EdgeS005G024082E2AtanIndex : Rat) / 4)) = q11EdgeS005G024082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G024082E2AtanReduced = N3.frac (28631571051950000000000) (65192603051556309600631) := by simp only [q11EdgeS005G024082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G024082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G024082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G024082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (65192603051556309600631 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (130385206103112619201262 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((28631571051950000000000 : Int) * 2 - (1 : Int) * 65192603051556309600631) * (130385206103112619201262 : Int) = (-7929460947656309600631 : Int) * 65192603051556309600631 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082E2AtanReduced - ((q11EdgeS005G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7929460947656309600631) (130385206103112619201262) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (65192603051556309600631 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (65192603051556309600631 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28631571051950000000000 : Int) * (1 : Int) * (65192603051556309600631 : Int) = (14315785525975000000000 : Int) * 65192603051556309600631 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082E2AtanReduced * ((q11EdgeS005G024082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (14315785525975000000000) (65192603051556309600631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (65192603051556309600631 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65192603051556309600631 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 65192603051556309600631 + (14315785525975000000000 : Int) * 1) * (65192603051556309600631 : Int) = (79508388577531309600631 : Int) * 1 * 65192603051556309600631 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082E2AtanReduced * ((q11EdgeS005G024082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (79508388577531309600631) (65192603051556309600631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (130385206103112619201262 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (65192603051556309600631 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (159016777155062619201262 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (79508388577531309600631 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-7929460947656309600631 : Int) * 65192603051556309600631 * (159016777155062619201262 : Int) = (-7929460947656309600631 : Int) * 130385206103112619201262 * (79508388577531309600631 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082E2AtanReduced - ((q11EdgeS005G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082E2AtanReduced * ((q11EdgeS005G024082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7929460947656309600631) (159016777155062619201262) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082E2AtanRatio = N3.frac (-7929460947656309600631) (159016777155062619201262) := by simp only [q11EdgeS005G024082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (159016777155062619201262 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (159016777155062619201262 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-7929460947656309600631 : Int) * 159016777155062619201262 = (-7929460947656309600631 : Int) * 159016777155062619201262 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082E2AtanReduced - ((q11EdgeS005G024082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082E2AtanReduced * ((q11EdgeS005G024082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082E2AtanDown_exact : rdn q11EdgeS005G024082E2AtanRatio = q11EdgeS005G024082E2AtanDown := by
  have hBridge1 : q11EdgeS005G024082E2AtanRatio = N3.frac (-7929460947656309600631) (159016777155062619201262) := by simp only [q11EdgeS005G024082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (159016777155062619201262 : Nat) := by decide +kernel
  have hInt3 : (-54827765158 : Int) * 159016777155062619201262 ≤ (-7929460947656309600631 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-7929460947656309600631 : Int) * 1099511627776 < ((-54827765158 : Int)+1) * 159016777155062619201262 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082E2AtanRatio) = N3.frac (-54827765158) 1099511627776 := root129_rdn_cert (-54827765158 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-54827765158 : Int) * 549755813888 = (-27413882579 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082E2AtanRatio) = q11EdgeS005G024082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082E2AtanUp_exact : rup q11EdgeS005G024082E2AtanRatio = q11EdgeS005G024082E2AtanUp := by
  have hBridge1 : q11EdgeS005G024082E2AtanRatio = N3.frac (-7929460947656309600631) (159016777155062619201262) := by simp only [q11EdgeS005G024082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (159016777155062619201262 : Nat) := by decide +kernel
  have hInt3 : ((-54827765157 : Int)-1) * 159016777155062619201262 < (-7929460947656309600631 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-7929460947656309600631 : Int) * 1099511627776 ≤ (-54827765157 : Int) * 159016777155062619201262 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082E2AtanRatio) = N3.frac (-54827765157) 1099511627776 := root129_rup_cert (-54827765157 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082E2AtanUp = N3.frac (-54827765157) (1099511627776) := by simp only [q11EdgeS005G024082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-54827765157 : Int) * 1099511627776 = (-54827765157 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082E2AtanRatio) = q11EdgeS005G024082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082E2AtanH0 : Rat := ((8730557293196775534941462304363795703539090148590003550696131162644961781724425605124831246369570986188453651595629701357 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G024082E2AtanH1 : Rat := ((9622620418169375254502664746126322915394893554919916549104066916224906682965456567057851282089883 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G024082E2AtanH2 : Rat := ((19097726281725456163317292469827626744145517232028163411319013727661893917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G024082E2AtanH3 : Rat := ((9025587700375378534740568028099335670959861939759 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G024082E2AtanH4 : Rat := ((3317782315317733433220815 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G024082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082E2AtanP1 : Rat := ((751520958055199691241 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G024082E2AtanP2 : Rat := ((564783750396205213688528063669101732120081 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G024082E2AtanP3 : Rat := ((424446825191764910395601863232169504580640649362444763535910521 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G024082E2AtanP4 : Rat := ((318980684711603032870094994912520256515608516014033876945371636592298634175003446561 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G024082E2AtanP5 : Rat := ((239720669775567500286162536672250767152526437872644789227644680028170827541183871817750726448278043272201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G024082E2AtanP6 : Rat := ((180155107415368639764419190484990379715751182669722338117727171263807916500614556664902036281554614053338350833303132518491441 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G024082E2AtanH6_exact : hsum (-q11EdgeS005G024082E2AtanDown ^ 2) 6 0 = q11EdgeS005G024082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge8 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (-751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082E2AtanH5_exact : hsum (-q11EdgeS005G024082E2AtanDown ^ 2) 5 1 = q11EdgeS005G024082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge8 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (-751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-751520958055199691241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH6)) = q11EdgeS005G024082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E2AtanDown ^ 2) 5 0 q11EdgeS005G024082E2AtanH6 q11EdgeS005G024082E2AtanH5 q11EdgeS005G024082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_40b88b8cfe912f5d : q11EdgeS005G024082E2AtanH4 = N3.frac (3317782315317733433220815) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanH4_exact : hsum (-q11EdgeS005G024082E2AtanDown ^ 2) 4 2 = q11EdgeS005G024082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge8 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (-751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E2AtanH4 = N3.frac (3317782315317733433220815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_40b88b8cfe912f5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-751520958055199691241 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-751520958055199691241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH5) = N3.frac (-751520958055199691241) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-751520958055199691241 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3317782315317733433220815 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH5)) = N3.frac (3317782315317733433220815) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3317782315317733433220815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3317782315317733433220815 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH5)) = q11EdgeS005G024082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E2AtanDown ^ 2) 4 1 q11EdgeS005G024082E2AtanH5 q11EdgeS005G024082E2AtanH4 q11EdgeS005G024082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ee79ad8b8097ef49 : q11EdgeS005G024082E2AtanH3 = N3.frac (9025587700375378534740568028099335670959861939759) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanH3_exact : hsum (-q11EdgeS005G024082E2AtanDown ^ 2) 3 3 = q11EdgeS005G024082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge8 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (-751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E2AtanH3 = N3.frac (9025587700375378534740568028099335670959861939759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee79ad8b8097ef49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E2AtanH4 = N3.frac (3317782315317733433220815) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_40b88b8cfe912f5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-751520958055199691241 : Int) * (3317782315317733433220815 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2493382944226181663533124904666501880174381415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH4) = N3.frac (-2493382944226181663533124904666501880174381415) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2493382944226181663533124904666501880174381415 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9025587700375378534740568028099335670959861939759 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH4)) = N3.frac (9025587700375378534740568028099335670959861939759) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9025587700375378534740568028099335670959861939759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9025587700375378534740568028099335670959861939759 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH4)) = q11EdgeS005G024082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E2AtanDown ^ 2) 3 2 q11EdgeS005G024082E2AtanH4 q11EdgeS005G024082E2AtanH3 q11EdgeS005G024082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef363fcd3f26fb8a : q11EdgeS005G024082E2AtanH2 = N3.frac (19097726281725456163317292469827626744145517232028163411319013727661893917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanH2_exact : hsum (-q11EdgeS005G024082E2AtanDown ^ 2) 2 4 = q11EdgeS005G024082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge8 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (-751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E2AtanH2 = N3.frac (19097726281725456163317292469827626744145517232028163411319013727661893917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef363fcd3f26fb8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E2AtanH3 = N3.frac (9025587700375378534740568028099335670959861939759) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee79ad8b8097ef49
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-751520958055199691241 : Int) * (9025587700375378534740568028099335670959861939759 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6782918315597331090370156080857562009791367765629623918300684141950919 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH3) = N3.frac (-6782918315597331090370156080857562009791367765629623918300684141950919) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6782918315597331090370156080857562009791367765629623918300684141950919 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19097726281725456163317292469827626744145517232028163411319013727661893917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH3)) = N3.frac (19097726281725456163317292469827626744145517232028163411319013727661893917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19097726281725456163317292469827626744145517232028163411319013727661893917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19097726281725456163317292469827626744145517232028163411319013727661893917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH3)) = q11EdgeS005G024082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E2AtanDown ^ 2) 2 3 q11EdgeS005G024082E2AtanH3 q11EdgeS005G024082E2AtanH2 q11EdgeS005G024082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_193b2e19e43e5844 : q11EdgeS005G024082E2AtanH1 = N3.frac (9622620418169375254502664746126322915394893554919916549104066916224906682965456567057851282089883) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanH1_exact : hsum (-q11EdgeS005G024082E2AtanDown ^ 2) 1 5 = q11EdgeS005G024082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge8 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (-751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E2AtanH1 = N3.frac (9622620418169375254502664746126322915394893554919916549104066916224906682965456567057851282089883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_193b2e19e43e5844
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E2AtanH2 = N3.frac (19097726281725456163317292469827626744145517232028163411319013727661893917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef363fcd3f26fb8a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-751520958055199691241 : Int) * (19097726281725456163317292469827626744145517232028163411319013727661893917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-14352341551918281302999592255836039160277239306387940305437212816748720458917789491059696080997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH2) = N3.frac (-14352341551918281302999592255836039160277239306387940305437212816748720458917789491059696080997) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-14352341551918281302999592255836039160277239306387940305437212816748720458917789491059696080997 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9622620418169375254502664746126322915394893554919916549104066916224906682965456567057851282089883 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH2)) = N3.frac (9622620418169375254502664746126322915394893554919916549104066916224906682965456567057851282089883) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9622620418169375254502664746126322915394893554919916549104066916224906682965456567057851282089883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9622620418169375254502664746126322915394893554919916549104066916224906682965456567057851282089883 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH2)) = q11EdgeS005G024082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E2AtanDown ^ 2) 1 4 q11EdgeS005G024082E2AtanH2 q11EdgeS005G024082E2AtanH1 q11EdgeS005G024082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d6edd3afeb185f7f : q11EdgeS005G024082E2AtanH0 = N3.frac (8730557293196775534941462304363795703539090148590003550696131162644961781724425605124831246369570986188453651595629701357) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanH0_exact : hsum (-q11EdgeS005G024082E2AtanDown ^ 2) 0 6 = q11EdgeS005G024082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge8 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (-751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E2AtanH0 = N3.frac (8730557293196775534941462304363795703539090148590003550696131162644961781724425605124831246369570986188453651595629701357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d6edd3afeb185f7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E2AtanH1 = N3.frac (9622620418169375254502664746126322915394893554919916549104066916224906682965456567057851282089883) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_193b2e19e43e5844
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-751520958055199691241 : Int) * (9622620418169375254502664746126322915394893554919916549104066916224906682965456567057851282089883 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-7231600915664175173537628244052093875392832028413902388082382680569478322795820062396438313707906316824171534809814803 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH1) = N3.frac (-7231600915664175173537628244052093875392832028413902388082382680569478322795820062396438313707906316824171534809814803) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-7231600915664175173537628244052093875392832028413902388082382680569478322795820062396438313707906316824171534809814803 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8730557293196775534941462304363795703539090148590003550696131162644961781724425605124831246369570986188453651595629701357 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH1)) = N3.frac (8730557293196775534941462304363795703539090148590003550696131162644961781724425605124831246369570986188453651595629701357) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8730557293196775534941462304363795703539090148590003550696131162644961781724425605124831246369570986188453651595629701357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8730557293196775534941462304363795703539090148590003550696131162644961781724425605124831246369570986188453651595629701357 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082E2AtanDown ^ 2)) * q11EdgeS005G024082E2AtanH1)) = q11EdgeS005G024082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E2AtanDown ^ 2) 0 5 q11EdgeS005G024082E2AtanH1 q11EdgeS005G024082E2AtanH0 q11EdgeS005G024082E2AtanH1_exact hBridge33
theorem q11EdgeS005G024082E2AtanP0_exact : (q11EdgeS005G024082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G024082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_660c5da139db11b7 : q11EdgeS005G024082E2AtanP1 = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanP1_exact : (q11EdgeS005G024082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G024082E2AtanP1 = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_660c5da139db11b7
  have hBridge2 : q11EdgeS005G024082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge10 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (751520958055199691241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E2AtanP0 * (q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (751520958055199691241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (751520958055199691241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E2AtanP0 * (q11EdgeS005G024082E2AtanDown ^ 2)) = q11EdgeS005G024082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2AtanDown ^ 2) 0 q11EdgeS005G024082E2AtanP0 q11EdgeS005G024082E2AtanP1 q11EdgeS005G024082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_29100b2c9e9f2025 : q11EdgeS005G024082E2AtanP2 = N3.frac (564783750396205213688528063669101732120081) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanP2_exact : (q11EdgeS005G024082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G024082E2AtanP2 = N3.frac (564783750396205213688528063669101732120081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29100b2c9e9f2025
  have hBridge2 : q11EdgeS005G024082E2AtanP1 = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_660c5da139db11b7
  have hBridge3 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge10 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (751520958055199691241 : Int) * (751520958055199691241 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (564783750396205213688528063669101732120081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E2AtanP1 * (q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (564783750396205213688528063669101732120081) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (564783750396205213688528063669101732120081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (564783750396205213688528063669101732120081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E2AtanP1 * (q11EdgeS005G024082E2AtanDown ^ 2)) = q11EdgeS005G024082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2AtanDown ^ 2) 1 q11EdgeS005G024082E2AtanP1 q11EdgeS005G024082E2AtanP2 q11EdgeS005G024082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d24458c42a0debf : q11EdgeS005G024082E2AtanP3 = N3.frac (424446825191764910395601863232169504580640649362444763535910521) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanP3_exact : (q11EdgeS005G024082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G024082E2AtanP3 = N3.frac (424446825191764910395601863232169504580640649362444763535910521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d24458c42a0debf
  have hBridge2 : q11EdgeS005G024082E2AtanP2 = N3.frac (564783750396205213688528063669101732120081) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_29100b2c9e9f2025
  have hBridge3 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge10 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (564783750396205213688528063669101732120081 : Int) * (751520958055199691241 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (424446825191764910395601863232169504580640649362444763535910521 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E2AtanP2 * (q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (424446825191764910395601863232169504580640649362444763535910521) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424446825191764910395601863232169504580640649362444763535910521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (424446825191764910395601863232169504580640649362444763535910521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E2AtanP2 * (q11EdgeS005G024082E2AtanDown ^ 2)) = q11EdgeS005G024082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2AtanDown ^ 2) 2 q11EdgeS005G024082E2AtanP2 q11EdgeS005G024082E2AtanP3 q11EdgeS005G024082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fdeac1acca9fd09b : q11EdgeS005G024082E2AtanP4 = N3.frac (318980684711603032870094994912520256515608516014033876945371636592298634175003446561) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanP4_exact : (q11EdgeS005G024082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G024082E2AtanP4 = N3.frac (318980684711603032870094994912520256515608516014033876945371636592298634175003446561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fdeac1acca9fd09b
  have hBridge2 : q11EdgeS005G024082E2AtanP3 = N3.frac (424446825191764910395601863232169504580640649362444763535910521) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0d24458c42a0debf
  have hBridge3 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge10 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (424446825191764910395601863232169504580640649362444763535910521 : Int) * (751520958055199691241 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (318980684711603032870094994912520256515608516014033876945371636592298634175003446561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E2AtanP3 * (q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (318980684711603032870094994912520256515608516014033876945371636592298634175003446561) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318980684711603032870094994912520256515608516014033876945371636592298634175003446561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (318980684711603032870094994912520256515608516014033876945371636592298634175003446561 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E2AtanP3 * (q11EdgeS005G024082E2AtanDown ^ 2)) = q11EdgeS005G024082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2AtanDown ^ 2) 3 q11EdgeS005G024082E2AtanP3 q11EdgeS005G024082E2AtanP4 q11EdgeS005G024082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e293f4bf5cd90578 : q11EdgeS005G024082E2AtanP5 = N3.frac (239720669775567500286162536672250767152526437872644789227644680028170827541183871817750726448278043272201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanP5_exact : (q11EdgeS005G024082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G024082E2AtanP5 = N3.frac (239720669775567500286162536672250767152526437872644789227644680028170827541183871817750726448278043272201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e293f4bf5cd90578
  have hBridge2 : q11EdgeS005G024082E2AtanP4 = N3.frac (318980684711603032870094994912520256515608516014033876945371636592298634175003446561) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fdeac1acca9fd09b
  have hBridge3 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge10 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (318980684711603032870094994912520256515608516014033876945371636592298634175003446561 : Int) * (751520958055199691241 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (239720669775567500286162536672250767152526437872644789227644680028170827541183871817750726448278043272201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E2AtanP4 * (q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (239720669775567500286162536672250767152526437872644789227644680028170827541183871817750726448278043272201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239720669775567500286162536672250767152526437872644789227644680028170827541183871817750726448278043272201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (239720669775567500286162536672250767152526437872644789227644680028170827541183871817750726448278043272201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E2AtanP4 * (q11EdgeS005G024082E2AtanDown ^ 2)) = q11EdgeS005G024082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2AtanDown ^ 2) 4 q11EdgeS005G024082E2AtanP4 q11EdgeS005G024082E2AtanP5 q11EdgeS005G024082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fab0fc89299380fe : q11EdgeS005G024082E2AtanP6 = N3.frac (180155107415368639764419190484990379715751182669722338117727171263807916500614556664902036281554614053338350833303132518491441) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanP6_exact : (q11EdgeS005G024082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G024082E2AtanP6 = N3.frac (180155107415368639764419190484990379715751182669722338117727171263807916500614556664902036281554614053338350833303132518491441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fab0fc89299380fe
  have hBridge2 : q11EdgeS005G024082E2AtanP5 = N3.frac (239720669775567500286162536672250767152526437872644789227644680028170827541183871817750726448278043272201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e293f4bf5cd90578
  have hBridge3 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-27413882579 : Int) * (-27413882579 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (751520958055199691241 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E2AtanDown ^ 2) = (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanDown) := pow_two q11EdgeS005G024082E2AtanDown
  have hBridge10 : (q11EdgeS005G024082E2AtanDown ^ 2) = N3.frac (751520958055199691241) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239720669775567500286162536672250767152526437872644789227644680028170827541183871817750726448278043272201 : Int) * (751520958055199691241 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (180155107415368639764419190484990379715751182669722338117727171263807916500614556664902036281554614053338350833303132518491441 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E2AtanP5 * (q11EdgeS005G024082E2AtanDown ^ 2)) = N3.frac (180155107415368639764419190484990379715751182669722338117727171263807916500614556664902036281554614053338350833303132518491441) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180155107415368639764419190484990379715751182669722338117727171263807916500614556664902036281554614053338350833303132518491441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (180155107415368639764419190484990379715751182669722338117727171263807916500614556664902036281554614053338350833303132518491441 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E2AtanP5 * (q11EdgeS005G024082E2AtanDown ^ 2)) = q11EdgeS005G024082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E2AtanDown ^ 2) 5 q11EdgeS005G024082E2AtanP5 q11EdgeS005G024082E2AtanP6 q11EdgeS005G024082E2AtanP5_exact hBridge19
def q11EdgeS005G024082E2AtanSeries : QI := ⟨((-940362991796005508226634505217904974597120760846071273949289784942706597081991880724960327168917262126951336631183918207443299015854397039444638452136448251 : Rat) / (45045 * 2 ^ 507)), ((-940362991778840048775384308796012816825831119089749266283242888848839255534851103280470506992835870216811420581685443507151876134195672166719653329071337221 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G024082E2AtanShifted : QI := ⟨((744851054746551815837521156436781304821288364496004785631882137426608403992978219641244022935034833080088464827225535318422359738877337550664615954628990610726810536537589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((148970210949637768324023621032177340537311736512762638983560485143274191685508027188651556215387543861190263755107038670996211283589639217815477237788726802448004156929743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS005G024082E2AtanPositive : QI := ⟨((416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353 : Rat) / (859165191650390625 * 2 ^ 507)), ((2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G024082E2AtanValue : QI := ⟨((-636052638647 : Rat) / 549755813888), ((-318026319323 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0b7ee37fe3343446 : q11EdgeS005G024082E2AtanSeries.lo = N3.frac (-940362991796005508226634505217904974597120760846071273949289784942706597081991880724960327168917262126951336631183918207443299015854397039444638452136448251) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76216e1a45a9605f : q11EdgeS005G024082E2AtanSeries.hi = N3.frac (-940362991778840048775384308796012816825831119089749266283242888848839255534851103280470506992835870216811420581685443507151876134195672166719653329071337221) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanSeries_exact : atser q11EdgeS005G024082E2AtanRatio = q11EdgeS005G024082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082E2AtanRatio q11EdgeS005G024082E2AtanDown q11EdgeS005G024082E2AtanUp q11EdgeS005G024082E2AtanH0 q11EdgeS005G024082E2AtanP6 q11EdgeS005G024082E2AtanSeries
    q11EdgeS005G024082E2AtanDown_exact q11EdgeS005G024082E2AtanUp_exact q11EdgeS005G024082E2AtanH0_exact q11EdgeS005G024082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E2AtanDown = N3.frac (-27413882579) (549755813888) := by simp only [q11EdgeS005G024082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082E2AtanUp = N3.frac (-54827765157) (1099511627776) := by simp only [q11EdgeS005G024082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082E2AtanH0 = N3.frac (8730557293196775534941462304363795703539090148590003550696131162644961781724425605124831246369570986188453651595629701357) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d6edd3afeb185f7f
  have hBridge7 : q11EdgeS005G024082E2AtanP6 = N3.frac (180155107415368639764419190484990379715751182669722338117727171263807916500614556664902036281554614053338350833303132518491441) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_fab0fc89299380fe
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-27413882579 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-27413882579 : Int) * (8730557293196775534941462304363795703539090148590003550696131162644961781724425605124831246369570986188453651595629701357 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-239338472484928480056305159250383854715565312069942019751976813402331733350136031675113144425165639053975499170426368622565634959703 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanH0) = N3.frac (-239338472484928480056305159250383854715565312069942019751976813402331733350136031675113144425165639053975499170426368622565634959703) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G024082E2AtanDown) = N3.frac (27413882579) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-27413882579) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (27413882579 : Int) * (180155107415368639764419190484990379715751182669722338117727171263807916500614556664902036281554614053338350833303132518491441 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4938750960692048070500737910089760331472226318488147915692708551383853255358484037749766273160535973233880792701678877574800909790506339 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G024082E2AtanDown) * q11EdgeS005G024082E2AtanP6) = N3.frac (4938750960692048070500737910089760331472226318488147915692708551383853255358484037749766273160535973233880792701678877574800909790506339) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4938750960692048070500737910089760331472226318488147915692708551383853255358484037749766273160535973233880792701678877574800909790506339 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (4938750960692048070500737910089760331472226318488147915692708551383853255358484037749766273160535973233880792701678877574800909790506339 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G024082E2AtanDown) * q11EdgeS005G024082E2AtanP6) / (13 : Rat)) = N3.frac (4938750960692048070500737910089760331472226318488147915692708551383853255358484037749766273160535973233880792701678877574800909790506339) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-239338472484928480056305159250383854715565312069942019751976813402331733350136031675113144425165639053975499170426368622565634959703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (4938750960692048070500737910089760331472226318488147915692708551383853255358484037749766273160535973233880792701678877574800909790506339 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-940362991796005508226634505217904974597120760846071273949289784942706597081991880724960327168917262126951336631183918207443299015854397039444638452136448251 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanH0) - (((-q11EdgeS005G024082E2AtanDown) * q11EdgeS005G024082E2AtanP6) / (13 : Rat))) = N3.frac (-940362991796005508226634505217904974597120760846071273949289784942706597081991880724960327168917262126951336631183918207443299015854397039444638452136448251) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-239338472484928480056305159250383854715565312069942019751976813402331733350136031675113144425165639053975499170426368622565634959703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (4938750960692048070500737910089760331472226318488147915692708551383853255358484037749766273160535973233880792701678877574800909790506339 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-940362991796005474001090347622011846027007043924032176846761397819841541331521619634857267534622880521071063628669623696649405593219775446074333603927518981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanH0) + (((-q11EdgeS005G024082E2AtanDown) * q11EdgeS005G024082E2AtanP6) / (13 : Rat))) = N3.frac (-940362991796005474001090347622011846027007043924032176846761397819841541331521619634857267534622880521071063628669623696649405593219775446074333603927518981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-54827765157 : Int) * 549755813888 - (-27413882579 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G024082E2AtanUp - q11EdgeS005G024082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-940362991796005474001090347622011846027007043924032176846761397819841541331521619634857267534622880521071063628669623696649405593219775446074333603927518981 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-940362991778840048775384308796012816825831119089749266283242888848839255534851103280470506992835870216811420581685443507151876134195672166719653329071337221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanH0) + (((-q11EdgeS005G024082E2AtanDown) * q11EdgeS005G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G024082E2AtanUp - q11EdgeS005G024082E2AtanDown)) = N3.frac (-940362991778840048775384308796012816825831119089749266283242888848839255534851103280470506992835870216811420581685443507151876134195672166719653329071337221) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G024082E2AtanSeries.lo = N3.frac (-940362991796005508226634505217904974597120760846071273949289784942706597081991880724960327168917262126951336631183918207443299015854397039444638452136448251) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b7ee37fe3343446
  have hBridge53 : q11EdgeS005G024082E2AtanSeries.hi = N3.frac (-940362991778840048775384308796012816825831119089749266283242888848839255534851103280470506992835870216811420581685443507151876134195672166719653329071337221) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76216e1a45a9605f
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-940362991796005508226634505217904974597120760846071273949289784942706597081991880724960327168917262126951336631183918207443299015854397039444638452136448251 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-940362991796005508226634505217904974597120760846071273949289784942706597081991880724960327168917262126951336631183918207443299015854397039444638452136448251 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanH0) - (((-q11EdgeS005G024082E2AtanDown) * q11EdgeS005G024082E2AtanP6) / (13 : Rat))) = q11EdgeS005G024082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-940362991778840048775384308796012816825831119089749266283242888848839255534851103280470506992835870216811420581685443507151876134195672166719653329071337221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-940362991778840048775384308796012816825831119089749266283242888848839255534851103280470506992835870216811420581685443507151876134195672166719653329071337221 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G024082E2AtanDown * q11EdgeS005G024082E2AtanH0) + (((-q11EdgeS005G024082E2AtanDown) * q11EdgeS005G024082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G024082E2AtanUp - q11EdgeS005G024082E2AtanDown)) = q11EdgeS005G024082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5262674376cd2631 : q11EdgeS005G024082E2AtanShifted.lo = N3.frac (744851054746551815837521156436781304821288364496004785631882137426608403992978219641244022935034833080088464827225535318422359738877337550664615954628990610726810536537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d9f0db456d123c5 : q11EdgeS005G024082E2AtanShifted.hi = N3.frac (148970210949637768324023621032177340537311736512762638983560485143274191685508027188651556215387543861190263755107038670996211283589639217815477237788726802448004156929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanShifted_exact : atanS q11EdgeS005G024082E2AtanReduced = q11EdgeS005G024082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082E2AtanReduced q11EdgeS005G024082E2AtanRatio q11EdgeS005G024082E2AtanIndex q11EdgeS005G024082E2AtanSeries q11EdgeS005G024082E2AtanShifted
    q11EdgeS005G024082E2AtanIndex_exact q11EdgeS005G024082E2AtanRatio_exact q11EdgeS005G024082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082E2AtanSeries.lo = N3.frac (-940362991796005508226634505217904974597120760846071273949289784942706597081991880724960327168917262126951336631183918207443299015854397039444638452136448251) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0b7ee37fe3343446
  have hBridge9 : q11EdgeS005G024082E2AtanSeries.hi = N3.frac (-940362991778840048775384308796012816825831119089749266283242888848839255534851103280470506992835870216811420581685443507151876134195672166719653329071337221) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76216e1a45a9605f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-940362991796005508226634505217904974597120760846071273949289784942706597081991880724960327168917262126951336631183918207443299015854397039444638452136448251 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (744851054746551815837521156436781304821288364496004785631882137426608403992978219641244022935034833080088464827225535318422359738877337550664615954628990610726810536537589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G024082E2AtanSeries.lo) = N3.frac (744851054746551815837521156436781304821288364496004785631882137426608403992978219641244022935034833080088464827225535318422359738877337550664615954628990610726810536537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-940362991778840048775384308796012816825831119089749266283242888848839255534851103280470506992835870216811420581685443507151876134195672166719653329071337221 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (148970210949637768324023621032177340537311736512762638983560485143274191685508027188651556215387543861190263755107038670996211283589639217815477237788726802448004156929743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G024082E2AtanSeries.hi) = N3.frac (148970210949637768324023621032177340537311736512762638983560485143274191685508027188651556215387543861190263755107038670996211283589639217815477237788726802448004156929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082E2AtanShifted.lo = N3.frac (744851054746551815837521156436781304821288364496004785631882137426608403992978219641244022935034833080088464827225535318422359738877337550664615954628990610726810536537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5262674376cd2631
  have hBridge21 : q11EdgeS005G024082E2AtanShifted.hi = N3.frac (148970210949637768324023621032177340537311736512762638983560485143274191685508027188651556215387543861190263755107038670996211283589639217815477237788726802448004156929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d9f0db456d123c5
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (744851054746551815837521156436781304821288364496004785631882137426608403992978219641244022935034833080088464827225535318422359738877337550664615954628990610726810536537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (744851054746551815837521156436781304821288364496004785631882137426608403992978219641244022935034833080088464827225535318422359738877337550664615954628990610726810536537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G024082E2AtanSeries.lo) = q11EdgeS005G024082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (148970210949637768324023621032177340537311736512762638983560485143274191685508027188651556215387543861190263755107038670996211283589639217815477237788726802448004156929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (148970210949637768324023621032177340537311736512762638983560485143274191685508027188651556215387543861190263755107038670996211283589639217815477237788726802448004156929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G024082E2AtanSeries.hi) = q11EdgeS005G024082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_695d94a80968b65c : q11EdgeS005G024082E2AtanPositive.lo = N3.frac (416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7d05c784eafc247a : q11EdgeS005G024082E2AtanPositive.hi = N3.frac (2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E2AtanPositive_exact : atanP q11EdgeS005G024082E2AtanMagnitude = q11EdgeS005G024082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082E2AtanMagnitude q11EdgeS005G024082E2AtanReduced q11EdgeS005G024082E2AtanShifted q11EdgeS005G024082E2AtanPositive
    q11EdgeS005G024082E2AtanReduced_exact q11EdgeS005G024082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E2AtanMagnitude = N3.frac (65192603051556309600631) (28631571051950000000000) := by simp only [q11EdgeS005G024082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 28631571051950000000000 < (65192603051556309600631 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G024082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G024082E2AtanShifted.lo = N3.frac (744851054746551815837521156436781304821288364496004785631882137426608403992978219641244022935034833080088464827225535318422359738877337550664615954628990610726810536537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5262674376cd2631
  have hBridge24 : q11EdgeS005G024082E2AtanShifted.hi = N3.frac (148970210949637768324023621032177340537311736512762638983560485143274191685508027188651556215387543861190263755107038670996211283589639217815477237788726802448004156929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d9f0db456d123c5
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (148970210949637768324023621032177340537311736512762638983560485143274191685508027188651556215387543861190263755107038670996211283589639217815477237788726802448004156929743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082E2AtanShifted.hi) = N3.frac (416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (744851054746551815837521156436781304821288364496004785631882137426608403992978219641244022935034833080088464827225535318422359738877337550664615954628990610726810536537589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082E2AtanShifted.lo) = N3.frac (2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G024082E2AtanPositive.lo = N3.frac (416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_695d94a80968b65c
  have hBridge46 : q11EdgeS005G024082E2AtanPositive.hi = N3.frac (2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d05c784eafc247a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082E2AtanShifted.hi) = q11EdgeS005G024082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082E2AtanShifted.lo) = q11EdgeS005G024082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G024082E2AtanValue_exact : atanI q11EdgeS005G024082E2AtanArgument = q11EdgeS005G024082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082E2AtanArgument q11EdgeS005G024082E2AtanMagnitude q11EdgeS005G024082E2AtanPositive q11EdgeS005G024082E2AtanValue
    q11EdgeS005G024082E2AtanMagnitude_exact q11EdgeS005G024082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E2AtanArgument = N3.frac (-65192603051556309600631) (28631571051950000000000) := by simp only [q11EdgeS005G024082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-65192603051556309600631 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082E2AtanPositive.lo = N3.frac (416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_695d94a80968b65c
  have hBridge10 : q11EdgeS005G024082E2AtanPositive.hi = N3.frac (2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d05c784eafc247a
  have hBridge11 : (-q11EdgeS005G024082E2AtanPositive.hi) = N3.frac (-2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1272105277294 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (-2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 626016193557648693591622279320082944672117430405752313966963840282186291465725754534525640572705410787324367683062631327548469064644594409227440977951183422241200043720704 rfl
  have hInt14 : (-2082464982663176813318569366980179060437110668570245966296045309735821049242597840227719736968457798041619942967240195979143565652113271226973185270855585549982236276789771 : Int) * 1099511627776 < ((-1272105277294 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1173909098589344843209453525045141711231186292299446092310805442870772044216019427651959971107230535976124004955193513675017342960616727979532123539424816577758799956279295 rfl
  have hBridge15 : (rdn (-q11EdgeS005G024082E2AtanPositive.hi)) = N3.frac (-1272105277294) 1099511627776 := root129_rdn_cert (-1272105277294 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G024082E2AtanPositive.lo) = N3.frac (-416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((-1272105277292 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (-416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 125203958848060096036228975749970466717996877132971740477555617864752646215481515995114599395061513459564744049970636878272793572893122823910786733707846446035013124227071 rfl
  have hInt19 : (-416492996532307957505394558359067738977566994296122286746121700566506500555329415501988237429629237180964932192106171641753525421970226392709517195282927107305045641218353 : Int) * 1099511627776 ≤ (-1272105277292 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 234781099581338611323986185123074464462663867408067940777998238765839020920867520442182522940925675893124930477680592122240368832159141653841126169767353553964986875772928 rfl
  have hBridge20 : (rup (-q11EdgeS005G024082E2AtanPositive.lo)) = N3.frac (-1272105277292) 1099511627776 := root129_rup_cert (-1272105277292 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082E2AtanValue.lo = N3.frac (-636052638647) (549755813888) := by simp only [q11EdgeS005G024082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G024082E2AtanValue.hi = N3.frac (-318026319323) (274877906944) := by simp only [q11EdgeS005G024082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1272105277294 : Int) * 549755813888 = (-636052638647 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G024082E2AtanPositive.hi)) = q11EdgeS005G024082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1272105277292 : Int) * 274877906944 = (-318026319323 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G024082E2AtanPositive.lo)) = q11EdgeS005G024082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G024082E2 : EV := ⟨⟨((-361365143303 : Rat) / 1099511627776), ((-180682571649 : Rat) / 549755813888)⟩, ⟨((741837598881 : Rat) / 1099511627776), ((370918799441 : Rat) / 549755813888)⟩, ⟨((-636052638647 : Rat) / 549755813888), ((-318026319323 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G024082E2AtU_exact : edge q11EdgeS005G024082E2U q11EdgeS005G024082Y = q11EdgeS005G024082E2 := by
  refine q11Edge082_exact q11EdgeS005G024082E2U q11EdgeS005G024082Y q11EdgeS005G024082E2LogArgument q11EdgeS005G024082E2AtanArgument q11EdgeS005G024082E2LogValue q11EdgeS005G024082E2AtanValue q11EdgeS005G024082E2
    q11EdgeS005G024082E2LogArgument_exact q11EdgeS005G024082E2AtanArgument_exact q11EdgeS005G024082E2LogValue_exact q11EdgeS005G024082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E2U = N3.frac (-65192603051556309600631) (36264348921754399405000) := by simp only [q11EdgeS005G024082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (36264348921754399405000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-65192603051556309600631 : Int) * 1 < (0 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G024082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082E2LogValue.lo = N3.frac (741837598881) (549755813888) := by simp only [q11EdgeS005G024082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082E2LogValue.hi = N3.frac (370918799441) (274877906944) := by simp only [q11EdgeS005G024082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (741837598881 : Int) * (1099511627776 : Int) = (741837598881 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.lo) = N3.frac (741837598881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (370918799441 : Int) * (549755813888 : Int) = (370918799441 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.hi) = N3.frac (370918799441) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082E2AtanValue.lo = N3.frac (-636052638647) (549755813888) := by simp only [q11EdgeS005G024082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082E2AtanValue.hi = N3.frac (-318026319323) (274877906944) := by simp only [q11EdgeS005G024082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((370918799441 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-178837014447 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.hi) - (1 : Rat)) = N3.frac (-178837014447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-65192603051556309600631 : Int) * (-178837014447 : Int) * (19936536656597505073740397936640000 : Int) = (11658850493768712025882050947316057 : Int) * 36264348921754399405000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.hi) - (1 : Rat))) = N3.frac (11658850493768712025882050947316057) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (-636052638647 : Int) * (31150838525933601677719371776 : Int) = (-28454978619065404710486953125 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082E2AtanValue.lo) = N3.frac (-28454978619065404710486953125) (31150838525933601677719371776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((11658850493768712025882050947316057 : Int) * 31150838525933601677719371776 + (-28454978619065404710486953125 : Int) * 19936536656597505073740397936640000) * (19936536656597505073740397936640000 : Int) = (-6552335822433146988829599052683943 : Int) * 19936536656597505073740397936640000 * 31150838525933601677719371776 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E2AtanValue.lo)) = N3.frac (-6552335822433146988829599052683943) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((741837598881 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-357674028895 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.lo) - (1 : Rat)) = N3.frac (-357674028895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (7974614662639002029496159174656000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-65192603051556309600631 : Int) * (-357674028895 : Int) * (7974614662639002029496159174656000 : Int) = (4663540197520523330963131640846549 : Int) * 36264348921754399405000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.lo) - (1 : Rat))) = N3.frac (4663540197520523330963131640846549) (7974614662639002029496159174656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (15575419262966800838859685888 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (-318026319323 : Int) * (15575419262966800838859685888 : Int) = (-14227489309510333940359140625 : Int) * 7252869784350879881 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082E2AtanValue.hi) = N3.frac (-14227489309510333940359140625) (15575419262966800838859685888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7974614662639002029496159174656000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (15575419262966800838859685888 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (7974614662639002029496159174656000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((4663540197520523330963131640846549 : Int) * 15575419262966800838859685888 + (-14227489309510333940359140625 : Int) * 7974614662639002029496159174656000) * (7974614662639002029496159174656000 : Int) = (-2620934328948767646500748359153451 : Int) * 7974614662639002029496159174656000 * 15575419262966800838859685888 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E2AtanValue.hi)) = N3.frac (-2620934328948767646500748359153451) (7974614662639002029496159174656000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (19936536656597505073740397936640000 : Nat) := by decide +kernel
  have hInt79 : (-361365143303 : Int) * 19936536656597505073740397936640000 ≤ (-6552335822433146988829599052683943 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-6552335822433146988829599052683943 : Int) * 1099511627776 < ((-361365143303 : Int)+1) * 19936536656597505073740397936640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E2AtanValue.lo))) = N3.frac (-361365143303) 1099511627776 := root129_rdn_cert (-361365143303 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7974614662639002029496159174656000 : Nat) := by decide +kernel
  have hInt83 : ((-361365143298 : Int)-1) * 7974614662639002029496159174656000 < (-2620934328948767646500748359153451 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-2620934328948767646500748359153451 : Int) * 1099511627776 ≤ (-361365143298 : Int) * 7974614662639002029496159174656000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E2AtanValue.hi))) = N3.frac (-361365143298) 1099511627776 := root129_rup_cert (-361365143298 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082E2.g.lo = N3.frac (-361365143303) (1099511627776) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-361365143303 : Int) * 1099511627776 = (-361365143303 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E2AtanValue.lo))) = q11EdgeS005G024082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082E2.g.hi = N3.frac (-180682571649) (549755813888) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-361365143298 : Int) * 549755813888 = (-180682571649 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E2AtanValue.hi))) = q11EdgeS005G024082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082E2.l.lo = N3.frac (741837598881) (1099511627776) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (741837598881 : Int) * 1099511627776 = (741837598881 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.lo) = q11EdgeS005G024082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082E2.l.hi = N3.frac (370918799441) (549755813888) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (370918799441 : Int) * 549755813888 = (370918799441 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E2LogValue.hi) = q11EdgeS005G024082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082E2.a.lo = N3.frac (-636052638647) (549755813888) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-636052638647 : Int) * 549755813888 = (-636052638647 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082E2AtanValue.lo = q11EdgeS005G024082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082E2.a.hi = N3.frac (-318026319323) (274877906944) := by simp only [q11EdgeS005G024082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-318026319323 : Int) * 274877906944 = (-318026319323 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082E2AtanValue.hi = q11EdgeS005G024082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082E2_exact : edge (q11EdgeS005G024082X - 2) q11EdgeS005G024082Y = q11EdgeS005G024082E2 := by
  rw [q11EdgeS005G024082E2U_exact]
  exact q11EdgeS005G024082E2AtU_exact

end Li2Lean.P0.Q11Data
end
