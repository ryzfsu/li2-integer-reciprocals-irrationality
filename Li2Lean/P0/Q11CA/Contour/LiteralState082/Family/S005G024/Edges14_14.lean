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

def q11EdgeS005G024082E0U : Rat := ((7336094791952489209369 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082E0LogArgument : Rat := ((873585147699373665535380994287722382717378161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082E0AtanArgument : Rat := ((7336094791952489209369 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082E0U_exact : q11EdgeS005G024082X = q11EdgeS005G024082E0U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E0U = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7336094791952489209369 : Int) * 36264348921754399405000 = (7336094791952489209369 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082X = q11EdgeS005G024082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G024082E0LogArgument_exact : q11EdgeS005G024082E0U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082E0LogArgument := by
  have hBridge1 : q11EdgeS005G024082E0U = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7336094791952489209369 : Int) * (7336094791952489209369 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (53818286796512435936578494287722382717378161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E0U * q11EdgeS005G024082E0U) = N3.frac (53818286796512435936578494287722382717378161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0U ^ 2) = (q11EdgeS005G024082E0U * q11EdgeS005G024082E0U) := pow_two q11EdgeS005G024082E0U
  have hBridge8 : (q11EdgeS005G024082E0U ^ 2) = N3.frac (53818286796512435936578494287722382717378161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((53818286796512435936578494287722382717378161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (873585147699373665535380994287722382717378161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082E0U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (873585147699373665535380994287722382717378161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082E0LogArgument = N3.frac (873585147699373665535380994287722382717378161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (873585147699373665535380994287722382717378161 : Int) * 1315103002718749470738998702472264354025000000 = (873585147699373665535380994287722382717378161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082E0U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082E0AtanArgument_exact : q11EdgeS005G024082E0U / q11EdgeS005G024082Y = q11EdgeS005G024082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G024082E0U = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (7336094791952489209369 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (7336094791952489209369 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E0U / q11EdgeS005G024082Y) = N3.frac (7336094791952489209369) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082E0AtanArgument = N3.frac (7336094791952489209369) (28631571051950000000000) := by simp only [q11EdgeS005G024082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7336094791952489209369 : Int) * 28631571051950000000000 = (7336094791952489209369 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082E0U / q11EdgeS005G024082Y) = q11EdgeS005G024082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082E0LogK : Int := -1
def q11EdgeS005G024082E0LogDown : Rat := ((730373990297 : Rat) / 549755813888)
def q11EdgeS005G024082E0LogUp : Rat := ((1460747980595 : Rat) / 1099511627776)
def q11EdgeS005G024082E0LogY : Rat := ((180618176409 : Rat) / 1280129804185)
theorem q11EdgeS005G024082E0LogK_exact : logRed q11EdgeS005G024082E0LogArgument = q11EdgeS005G024082E0LogK := by
  have hBridge1 : q11EdgeS005G024082E0LogArgument = N3.frac (873585147699373665535380994287722382717378161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-375346379879462914550347516531244634371128559 : Int) * 873585147699373665535380994287722382717378161 + (249331818137100346840981644459598897780354046 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082E0LogArgument.num = (873585147699373665535380994287722382717378161 : Int) ∧ q11EdgeS005G024082E0LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (-375346379879462914550347516531244634371128559) (249331818137100346840981644459598897780354046) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 873585147699373665535380994287722382717378161 := by decide +kernel
  have hInt6 : (873585147699373665535380994287722382717378161 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 873585147699373665535380994287722382717378161 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hInt9 : (1315103002718749470738998702472264354025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1315103002718749470738998702472264354025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (873585147699373665535380994287722382717378161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (873585147699373665535380994287722382717378161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082E0LogArgument / pow2z (0 : Int)) = N3.frac (873585147699373665535380994287722382717378161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (873585147699373665535380994287722382717378161 : Int) * 3 ≤ (4 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082E0LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (873585147699373665535380994287722382717378161 : Int) * 3 < (2 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G024082E0LogArgument / pow2z (0 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 149 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082E0LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 873585147699373665535380994287722382717378161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G024082E0LogArgument 0 he hBridge42 hBridge46
theorem q11EdgeS005G024082E0LogDown_exact : rdn (q11EdgeS005G024082E0LogArgument / pow2z q11EdgeS005G024082E0LogK) = q11EdgeS005G024082E0LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G024082E0LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G024082E0LogK]
  have hBridge9 : pow2z q11EdgeS005G024082E0LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G024082E0LogArgument = N3.frac (873585147699373665535380994287722382717378161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (657551501359374735369499351236132177012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (873585147699373665535380994287722382717378161 : Int) * 2 * (657551501359374735369499351236132177012500000 : Int) = (873585147699373665535380994287722382717378161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082E0LogArgument / pow2z q11EdgeS005G024082E0LogK) = N3.frac (873585147699373665535380994287722382717378161) (657551501359374735369499351236132177012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (657551501359374735369499351236132177012500000 : Nat) := by decide +kernel
  have hInt18 : (1460747980594 : Int) * 657551501359374735369499351236132177012500000 ≤ (873585147699373665535380994287722382717378161 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (873585147699373665535380994287722382717378161 : Int) * 1099511627776 < ((1460747980594 : Int)+1) * 657551501359374735369499351236132177012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G024082E0LogArgument / pow2z q11EdgeS005G024082E0LogK)) = N3.frac (1460747980594) 1099511627776 := root129_rdn_cert (1460747980594 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082E0LogDown = N3.frac (730373990297) (549755813888) := by simp only [q11EdgeS005G024082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1460747980594 : Int) * 549755813888 = (730373990297 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G024082E0LogArgument / pow2z q11EdgeS005G024082E0LogK)) = q11EdgeS005G024082E0LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G024082E0LogUp_exact : rup (q11EdgeS005G024082E0LogArgument / pow2z q11EdgeS005G024082E0LogK) = q11EdgeS005G024082E0LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G024082E0LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G024082E0LogK]
  have hBridge16 : pow2z q11EdgeS005G024082E0LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G024082E0LogArgument = N3.frac (873585147699373665535380994287722382717378161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (657551501359374735369499351236132177012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (873585147699373665535380994287722382717378161 : Int) * 2 * (657551501359374735369499351236132177012500000 : Int) = (873585147699373665535380994287722382717378161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G024082E0LogArgument / pow2z q11EdgeS005G024082E0LogK) = N3.frac (873585147699373665535380994287722382717378161) (657551501359374735369499351236132177012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (657551501359374735369499351236132177012500000 : Nat) := by decide +kernel
  have hInt25 : ((1460747980595 : Int)-1) * 657551501359374735369499351236132177012500000 < (873585147699373665535380994287722382717378161 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (873585147699373665535380994287722382717378161 : Int) * 1099511627776 ≤ (1460747980595 : Int) * 657551501359374735369499351236132177012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G024082E0LogArgument / pow2z q11EdgeS005G024082E0LogK)) = N3.frac (1460747980595) 1099511627776 := root129_rup_cert (1460747980595 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G024082E0LogUp = N3.frac (1460747980595) (1099511627776) := by simp only [q11EdgeS005G024082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1460747980595 : Int) * 1099511627776 = (1460747980595 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G024082E0LogArgument / pow2z q11EdgeS005G024082E0LogK)) = q11EdgeS005G024082E0LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G024082E0LogY_exact : logCoordinate q11EdgeS005G024082E0LogDown = q11EdgeS005G024082E0LogY := by
  have hBridge1 : q11EdgeS005G024082E0LogDown = N3.frac (730373990297) (549755813888) := by simp only [q11EdgeS005G024082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((730373990297 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (180618176409 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082E0LogDown - (1 : Rat)) = N3.frac (180618176409) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((730373990297 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1280129804185 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082E0LogDown + (1 : Rat)) = N3.frac (1280129804185) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (180618176409 : Int) * 549755813888 * (1280129804185 : Int) = (180618176409 : Int) * 549755813888 * (1280129804185 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082E0LogDown - (1 : Rat)) / (q11EdgeS005G024082E0LogDown + (1 : Rat))) = N3.frac (180618176409) (1280129804185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082E0LogDown = ((q11EdgeS005G024082E0LogDown - (1 : Rat)) / (q11EdgeS005G024082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082E0LogDown = N3.frac (180618176409) (1280129804185) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180618176409 : Int) * 1280129804185 = (180618176409 : Int) * 1280129804185 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082E0LogDown = q11EdgeS005G024082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082E0LogH0 : Rat := ((83280858262189640453760788535345153482843141679259134534668693016860352386414737501399470451518459785179160754553626766612 : Rat) / 82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375)
def q11EdgeS005G024082E0LogH1 : Rat := ((51092931047841352592129699405772701631576056979667201800789347257126337364274064061404511269013031 : Rat) / 151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125)
def q11EdgeS005G024082E0LogH2 : Rat := ((6249998085618605533270992632032307177127723424794148132898376435097157792 : Rat) / 30805062486328087664381591253465100637318156832948522258840872695000984375)
def q11EdgeS005G024082E0LogH3 : Rat := ((2727701044031374350524858145264419610570246137957 : Rat) / 18798105214487026682101584727143427816974441454375)
def q11EdgeS005G024082E0LogH4 : Rat := ((1665423800184891334170364 : Rat) / 14748590840064537991628025)
def q11EdgeS005G024082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082E0LogP1 : Rat := ((32622925649312644135281 : Rat) / 1638732315562726443514225)
def q11EdgeS005G024082E0LogP2 : Rat := ((1064255277920580803960833667800063604228948961 : Rat) / 2685443602069575240300226389591918259567777350625)
def q11EdgeS005G024082E0LogP3 : Rat := ((34719120803491672065594641769945062980093186427259760651659328393041 : Rat) / 4400723212332583952054513036209300091045450976135503179834410385000140625)
def q11EdgeS005G024082E0LogP4 : Rat := ((1132639296581812686887908481172140212301433825458277437735968612318756251791848514742979521 : Rat) / 7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625)
def q11EdgeS005G024082E0LogP5 : Rat := ((36950007559878248163454256504958831870183480710002097740151577965737244915548752193410176444008997141308536580401 : Rat) / 11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625)
def q11EdgeS005G024082E0LogP6 : Rat := ((1205417349367448208490923556700550854277878934468981543584385199741938544677015800822622907393984001908844763855646941989252027377227681 : Rat) / 19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625)
theorem q11EdgeS005G024082E0LogH6_exact : hsum (q11EdgeS005G024082E0LogY ^ 2) 6 0 = q11EdgeS005G024082E0LogH6 := by
  have hBridge1 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge8 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082E0LogH5_exact : hsum (q11EdgeS005G024082E0LogY ^ 2) 5 1 = q11EdgeS005G024082E0LogH5 := by
  have hBridge1 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge8 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32622925649312644135281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1638732315562726443514225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH6)) = q11EdgeS005G024082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 5 0 q11EdgeS005G024082E0LogH6 q11EdgeS005G024082E0LogH5 q11EdgeS005G024082E0LogH6_exact hBridge32
theorem q11EdgeS005G024082E0LogH4_exact : hsum (q11EdgeS005G024082E0LogY ^ 2) 4 2 = q11EdgeS005G024082E0LogH4 := by
  have hBridge1 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge8 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E0LogH4 = N3.frac (1665423800184891334170364) (14748590840064537991628025) := by simp only [q11EdgeS005G024082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32622925649312644135281 : Int) * (1 : Int) * (1638732315562726443514225 : Int) = (2965720513573876739571 : Int) * 1638732315562726443514225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH5) = N3.frac (2965720513573876739571) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14748590840064537991628025 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1638732315562726443514225 + (2965720513573876739571 : Int) * 9) * (14748590840064537991628025 : Int) = (1665423800184891334170364 : Int) * 9 * 1638732315562726443514225 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH5)) = N3.frac (1665423800184891334170364) (14748590840064537991628025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14748590840064537991628025 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14748590840064537991628025 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1665423800184891334170364 : Int) * 14748590840064537991628025 = (1665423800184891334170364 : Int) * 14748590840064537991628025 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH5)) = q11EdgeS005G024082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 4 1 q11EdgeS005G024082E0LogH5 q11EdgeS005G024082E0LogH4 q11EdgeS005G024082E0LogH5_exact hBridge32
theorem q11EdgeS005G024082E0LogH3_exact : hsum (q11EdgeS005G024082E0LogY ^ 2) 3 3 = q11EdgeS005G024082E0LogH3 := by
  have hBridge1 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge8 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E0LogH3 = N3.frac (2727701044031374350524858145264419610570246137957) (18798105214487026682101584727143427816974441454375) := by simp only [q11EdgeS005G024082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E0LogH4 = N3.frac (1665423800184891334170364) (14748590840064537991628025) := by simp only [q11EdgeS005G024082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14748590840064537991628025 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2685443602069575240300226389591918259567777350625 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32622925649312644135281 : Int) * (1665423800184891334170364 : Int) * (2685443602069575240300226389591918259567777350625 : Int) = (6036777423114158603518822238928764428924112476 : Int) * 1638732315562726443514225 * 14748590840064537991628025 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH4) = N3.frac (6036777423114158603518822238928764428924112476) (2685443602069575240300226389591918259567777350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2685443602069575240300226389591918259567777350625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (18798105214487026682101584727143427816974441454375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2685443602069575240300226389591918259567777350625 + (6036777423114158603518822238928764428924112476 : Int) * 7) * (18798105214487026682101584727143427816974441454375 : Int) = (2727701044031374350524858145264419610570246137957 : Int) * 7 * 2685443602069575240300226389591918259567777350625 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH4)) = N3.frac (2727701044031374350524858145264419610570246137957) (18798105214487026682101584727143427816974441454375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18798105214487026682101584727143427816974441454375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18798105214487026682101584727143427816974441454375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2727701044031374350524858145264419610570246137957 : Int) * 18798105214487026682101584727143427816974441454375 = (2727701044031374350524858145264419610570246137957 : Int) * 18798105214487026682101584727143427816974441454375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH4)) = q11EdgeS005G024082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 3 2 q11EdgeS005G024082E0LogH4 q11EdgeS005G024082E0LogH3 q11EdgeS005G024082E0LogH4_exact hBridge32
theorem q11EdgeS005G024082E0LogH2_exact : hsum (q11EdgeS005G024082E0LogY ^ 2) 2 4 = q11EdgeS005G024082E0LogH2 := by
  have hBridge1 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge8 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E0LogH2 = N3.frac (6249998085618605533270992632032307177127723424794148132898376435097157792) (30805062486328087664381591253465100637318156832948522258840872695000984375) := by simp only [q11EdgeS005G024082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E0LogH3 = N3.frac (2727701044031374350524858145264419610570246137957) (18798105214487026682101584727143427816974441454375) := by simp only [q11EdgeS005G024082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (18798105214487026682101584727143427816974441454375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30805062486328087664381591253465100637318156832948522258840872695000984375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32622925649312644135281 : Int) * (2727701044031374350524858145264419610570246137957 : Int) * (30805062486328087664381591253465100637318156832948522258840872695000984375 : Int) = (88985588352988000394674381339287049664092058204443681130201896096960917 : Int) * 1638732315562726443514225 * 18798105214487026682101584727143427816974441454375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH3) = N3.frac (88985588352988000394674381339287049664092058204443681130201896096960917) (30805062486328087664381591253465100637318156832948522258840872695000984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30805062486328087664381591253465100637318156832948522258840872695000984375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30805062486328087664381591253465100637318156832948522258840872695000984375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30805062486328087664381591253465100637318156832948522258840872695000984375 + (88985588352988000394674381339287049664092058204443681130201896096960917 : Int) * 5) * (30805062486328087664381591253465100637318156832948522258840872695000984375 : Int) = (6249998085618605533270992632032307177127723424794148132898376435097157792 : Int) * 5 * 30805062486328087664381591253465100637318156832948522258840872695000984375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH3)) = N3.frac (6249998085618605533270992632032307177127723424794148132898376435097157792) (30805062486328087664381591253465100637318156832948522258840872695000984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30805062486328087664381591253465100637318156832948522258840872695000984375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30805062486328087664381591253465100637318156832948522258840872695000984375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6249998085618605533270992632032307177127723424794148132898376435097157792 : Int) * 30805062486328087664381591253465100637318156832948522258840872695000984375 = (6249998085618605533270992632032307177127723424794148132898376435097157792 : Int) * 30805062486328087664381591253465100637318156832948522258840872695000984375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH3)) = q11EdgeS005G024082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 2 3 q11EdgeS005G024082E0LogH3 q11EdgeS005G024082E0LogH2 q11EdgeS005G024082E0LogH3_exact hBridge32
theorem q11EdgeS005G024082E0LogH1_exact : hsum (q11EdgeS005G024082E0LogY ^ 2) 1 5 = q11EdgeS005G024082E0LogH1 := by
  have hBridge1 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge8 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E0LogH1 = N3.frac (51092931047841352592129699405772701631576056979667201800789347257126337364274064061404511269013031) (151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125) := by simp only [q11EdgeS005G024082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E0LogH2 = N3.frac (6249998085618605533270992632032307177127723424794148132898376435097157792) (30805062486328087664381591253465100637318156832948522258840872695000984375) := by simp only [q11EdgeS005G024082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (30805062486328087664381591253465100637318156832948522258840872695000984375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50481251379274906202939862237576307659059309806978970986205528858346055505348753705429209315234375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32622925649312644135281 : Int) * (6249998085618605533270992632032307177127723424794148132898376435097157792 : Int) * (50481251379274906202939862237576307659059309806978970986205528858346055505348753705429209315234375 : Int) = (203893222855482129729945722732131324172249057562743604861272799593427286308436785325100651259552 : Int) * 1638732315562726443514225 * 30805062486328087664381591253465100637318156832948522258840872695000984375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH2) = N3.frac (203893222855482129729945722732131324172249057562743604861272799593427286308436785325100651259552) (50481251379274906202939862237576307659059309806978970986205528858346055505348753705429209315234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50481251379274906202939862237576307659059309806978970986205528858346055505348753705429209315234375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50481251379274906202939862237576307659059309806978970986205528858346055505348753705429209315234375 + (203893222855482129729945722732131324172249057562743604861272799593427286308436785325100651259552 : Int) * 3) * (151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125 : Int) = (51092931047841352592129699405772701631576056979667201800789347257126337364274064061404511269013031 : Int) * 3 * 50481251379274906202939862237576307659059309806978970986205528858346055505348753705429209315234375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH2)) = N3.frac (51092931047841352592129699405772701631576056979667201800789347257126337364274064061404511269013031) (151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51092931047841352592129699405772701631576056979667201800789347257126337364274064061404511269013031 : Int) * 151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125 = (51092931047841352592129699405772701631576056979667201800789347257126337364274064061404511269013031 : Int) * 151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH2)) = q11EdgeS005G024082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 1 4 q11EdgeS005G024082E0LogH2 q11EdgeS005G024082E0LogH1 q11EdgeS005G024082E0LogH2_exact hBridge32
theorem q11EdgeS005G024082E0LogH0_exact : hsum (q11EdgeS005G024082E0LogY ^ 2) 0 6 = q11EdgeS005G024082E0LogH0 := by
  have hBridge1 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge8 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082E0LogH0 = N3.frac (83280858262189640453760788535345153482843141679259134534668693016860352386414737501399470451518459785179160754553626766612) (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375) := by simp only [q11EdgeS005G024082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082E0LogH1 = N3.frac (51092931047841352592129699405772701631576056979667201800789347257126337364274064061404511269013031) (151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125) := by simp only [q11EdgeS005G024082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (32622925649312644135281 : Int) * (51092931047841352592129699405772701631576056979667201800789347257126337364274064061404511269013031 : Int) * (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 : Int) = (555600296926395337602354907734027381492560987792503314430207140662213100243614704548162162367656053412395039349105282237 : Int) * 1638732315562726443514225 * 151443754137824718608819586712728922977177929420936912958616586575038166516046261116287627945703125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH1) = N3.frac (555600296926395337602354907734027381492560987792503314430207140662213100243614704548162162367656053412395039349105282237) (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 + (555600296926395337602354907734027381492560987792503314430207140662213100243614704548162162367656053412395039349105282237 : Int) * 1) * (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 : Int) = (83280858262189640453760788535345153482843141679259134534668693016860352386414737501399470451518459785179160754553626766612 : Int) * 1 * 82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH1)) = N3.frac (83280858262189640453760788535345153482843141679259134534668693016860352386414737501399470451518459785179160754553626766612) (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (83280858262189640453760788535345153482843141679259134534668693016860352386414737501399470451518459785179160754553626766612 : Int) * 82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 = (83280858262189640453760788535345153482843141679259134534668693016860352386414737501399470451518459785179160754553626766612 : Int) * 82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082E0LogY ^ 2) * q11EdgeS005G024082E0LogH1)) = q11EdgeS005G024082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 0 5 q11EdgeS005G024082E0LogH1 q11EdgeS005G024082E0LogH0 q11EdgeS005G024082E0LogH1_exact hBridge32
theorem q11EdgeS005G024082E0LogP0_exact : (q11EdgeS005G024082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082E0LogP0 := by
  have hBridge1 : q11EdgeS005G024082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082E0LogP1_exact : (q11EdgeS005G024082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082E0LogP1 := by
  have hBridge1 : q11EdgeS005G024082E0LogP1 = N3.frac (32622925649312644135281) (1638732315562726443514225) := by simp only [q11EdgeS005G024082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge10 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (32622925649312644135281 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1 * 1638732315562726443514225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E0LogP0 * (q11EdgeS005G024082E0LogY ^ 2)) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32622925649312644135281 : Int) * 1638732315562726443514225 = (32622925649312644135281 : Int) * 1638732315562726443514225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E0LogP0 * (q11EdgeS005G024082E0LogY ^ 2)) = q11EdgeS005G024082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 0 q11EdgeS005G024082E0LogP0 q11EdgeS005G024082E0LogP1 q11EdgeS005G024082E0LogP0_exact hBridge19
theorem q11EdgeS005G024082E0LogP2_exact : (q11EdgeS005G024082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082E0LogP2 := by
  have hBridge1 : q11EdgeS005G024082E0LogP2 = N3.frac (1064255277920580803960833667800063604228948961) (2685443602069575240300226389591918259567777350625) := by simp only [q11EdgeS005G024082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E0LogP1 = N3.frac (32622925649312644135281) (1638732315562726443514225) := by simp only [q11EdgeS005G024082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge10 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge9.trans hBridge8
  have hInt11 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2685443602069575240300226389591918259567777350625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32622925649312644135281 : Int) * (32622925649312644135281 : Int) * (2685443602069575240300226389591918259567777350625 : Int) = (1064255277920580803960833667800063604228948961 : Int) * 1638732315562726443514225 * 1638732315562726443514225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E0LogP1 * (q11EdgeS005G024082E0LogY ^ 2)) = N3.frac (1064255277920580803960833667800063604228948961) (2685443602069575240300226389591918259567777350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2685443602069575240300226389591918259567777350625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2685443602069575240300226389591918259567777350625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1064255277920580803960833667800063604228948961 : Int) * 2685443602069575240300226389591918259567777350625 = (1064255277920580803960833667800063604228948961 : Int) * 2685443602069575240300226389591918259567777350625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E0LogP1 * (q11EdgeS005G024082E0LogY ^ 2)) = q11EdgeS005G024082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 1 q11EdgeS005G024082E0LogP1 q11EdgeS005G024082E0LogP2 q11EdgeS005G024082E0LogP1_exact hBridge19
theorem q11EdgeS005G024082E0LogP3_exact : (q11EdgeS005G024082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082E0LogP3 := by
  have hBridge1 : q11EdgeS005G024082E0LogP3 = N3.frac (34719120803491672065594641769945062980093186427259760651659328393041) (4400723212332583952054513036209300091045450976135503179834410385000140625) := by simp only [q11EdgeS005G024082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E0LogP2 = N3.frac (1064255277920580803960833667800063604228948961) (2685443602069575240300226389591918259567777350625) := by simp only [q11EdgeS005G024082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge10 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge9.trans hBridge8
  have hInt11 : (2685443602069575240300226389591918259567777350625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4400723212332583952054513036209300091045450976135503179834410385000140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1064255277920580803960833667800063604228948961 : Int) * (32622925649312644135281 : Int) * (4400723212332583952054513036209300091045450976135503179834410385000140625 : Int) = (34719120803491672065594641769945062980093186427259760651659328393041 : Int) * 2685443602069575240300226389591918259567777350625 * 1638732315562726443514225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E0LogP2 * (q11EdgeS005G024082E0LogY ^ 2)) = N3.frac (34719120803491672065594641769945062980093186427259760651659328393041) (4400723212332583952054513036209300091045450976135503179834410385000140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4400723212332583952054513036209300091045450976135503179834410385000140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4400723212332583952054513036209300091045450976135503179834410385000140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34719120803491672065594641769945062980093186427259760651659328393041 : Int) * 4400723212332583952054513036209300091045450976135503179834410385000140625 = (34719120803491672065594641769945062980093186427259760651659328393041 : Int) * 4400723212332583952054513036209300091045450976135503179834410385000140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E0LogP2 * (q11EdgeS005G024082E0LogY ^ 2)) = q11EdgeS005G024082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 2 q11EdgeS005G024082E0LogP2 q11EdgeS005G024082E0LogP3 q11EdgeS005G024082E0LogP2_exact hBridge19
theorem q11EdgeS005G024082E0LogP4_exact : (q11EdgeS005G024082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082E0LogP4 := by
  have hBridge1 : q11EdgeS005G024082E0LogP4 = N3.frac (1132639296581812686887908481172140212301433825458277437735968612318756251791848514742979521) (7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625) := by simp only [q11EdgeS005G024082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E0LogP3 = N3.frac (34719120803491672065594641769945062980093186427259760651659328393041) (4400723212332583952054513036209300091045450976135503179834410385000140625) := by simp only [q11EdgeS005G024082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge10 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge9.trans hBridge8
  have hInt11 : (4400723212332583952054513036209300091045450976135503179834410385000140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34719120803491672065594641769945062980093186427259760651659328393041 : Int) * (32622925649312644135281 : Int) * (7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625 : Int) = (1132639296581812686887908481172140212301433825458277437735968612318756251791848514742979521 : Int) * 4400723212332583952054513036209300091045450976135503179834410385000140625 * 1638732315562726443514225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E0LogP3 * (q11EdgeS005G024082E0LogY ^ 2)) = N3.frac (1132639296581812686887908481172140212301433825458277437735968612318756251791848514742979521) (7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1132639296581812686887908481172140212301433825458277437735968612318756251791848514742979521 : Int) * 7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625 = (1132639296581812686887908481172140212301433825458277437735968612318756251791848514742979521 : Int) * 7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E0LogP3 * (q11EdgeS005G024082E0LogY ^ 2)) = q11EdgeS005G024082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 3 q11EdgeS005G024082E0LogP3 q11EdgeS005G024082E0LogP4 q11EdgeS005G024082E0LogP3_exact hBridge19
theorem q11EdgeS005G024082E0LogP5_exact : (q11EdgeS005G024082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082E0LogP5 := by
  have hBridge1 : q11EdgeS005G024082E0LogP5 = N3.frac (36950007559878248163454256504958831870183480710002097740151577965737244915548752193410176444008997141308536580401) (11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625) := by simp only [q11EdgeS005G024082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E0LogP4 = N3.frac (1132639296581812686887908481172140212301433825458277437735968612318756251791848514742979521) (7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625) := by simp only [q11EdgeS005G024082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge10 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge9.trans hBridge8
  have hInt11 : (7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1132639296581812686887908481172140212301433825458277437735968612318756251791848514742979521 : Int) * (32622925649312644135281 : Int) * (11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625 : Int) = (36950007559878248163454256504958831870183480710002097740151577965737244915548752193410176444008997141308536580401 : Int) * 7211607339896415171848551748225186808437044258139852998029361265478007929335536243632744187890625 * 1638732315562726443514225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E0LogP4 * (q11EdgeS005G024082E0LogY ^ 2)) = N3.frac (36950007559878248163454256504958831870183480710002097740151577965737244915548752193410176444008997141308536580401) (11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (36950007559878248163454256504958831870183480710002097740151577965737244915548752193410176444008997141308536580401 : Int) * 11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625 = (36950007559878248163454256504958831870183480710002097740151577965737244915548752193410176444008997141308536580401 : Int) * 11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E0LogP4 * (q11EdgeS005G024082E0LogY ^ 2)) = q11EdgeS005G024082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 4 q11EdgeS005G024082E0LogP4 q11EdgeS005G024082E0LogP5 q11EdgeS005G024082E0LogP4_exact hBridge19
theorem q11EdgeS005G024082E0LogP6_exact : (q11EdgeS005G024082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082E0LogP6 := by
  have hBridge1 : q11EdgeS005G024082E0LogP6 = N3.frac (1205417349367448208490923556700550854277878934468981543584385199741938544677015800822622907393984001908844763855646941989252027377227681) (19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625) := by simp only [q11EdgeS005G024082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082E0LogP5 = N3.frac (36950007559878248163454256504958831870183480710002097740151577965737244915548752193410176444008997141308536580401) (11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625) := by simp only [q11EdgeS005G024082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge10 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge9.trans hBridge8
  have hInt11 : (11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (36950007559878248163454256504958831870183480710002097740151577965737244915548752193410176444008997141308536580401 : Int) * (32622925649312644135281 : Int) * (19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625 : Int) = (1205417349367448208490923556700550854277878934468981543584385199741938544677015800822622907393984001908844763855646941989252027377227681 : Int) * 11817893995037606445165490518230160871621511527352375888605497982314019898024446113835901184164400533109537959314931640625 * 1638732315562726443514225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082E0LogP5 * (q11EdgeS005G024082E0LogY ^ 2)) = N3.frac (1205417349367448208490923556700550854277878934468981543584385199741938544677015800822622907393984001908844763855646941989252027377227681) (19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1205417349367448208490923556700550854277878934468981543584385199741938544677015800822622907393984001908844763855646941989252027377227681 : Int) * 19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625 = (1205417349367448208490923556700550854277878934468981543584385199741938544677015800822622907393984001908844763855646941989252027377227681 : Int) * 19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082E0LogP5 * (q11EdgeS005G024082E0LogY ^ 2)) = q11EdgeS005G024082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0LogY ^ 2) 5 q11EdgeS005G024082E0LogP5 q11EdgeS005G024082E0LogP6 q11EdgeS005G024082E0LogP5_exact hBridge19
def q11EdgeS005G024082E0LogPositive : QI := ⟨((-449771357925 : Rat) / 1099511627776), ((-112442839471 : Rat) / 274877906944)⟩
theorem q11EdgeS005G024082E0LogPositive_exact : logPos q11EdgeS005G024082E0LogArgument q11EdgeS005G024082E0LogK = q11EdgeS005G024082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082E0LogArgument q11EdgeS005G024082E0LogK q11EdgeS005G024082E0LogDown q11EdgeS005G024082E0LogUp q11EdgeS005G024082E0LogY q11EdgeS005G024082E0LogH0 q11EdgeS005G024082E0LogP6 q11EdgeS005G024082E0LogPositive
    q11EdgeS005G024082E0LogDown_exact q11EdgeS005G024082E0LogUp_exact q11EdgeS005G024082E0LogY_exact q11EdgeS005G024082E0LogH0_exact q11EdgeS005G024082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E0LogDown = N3.frac (730373990297) (549755813888) := by simp only [q11EdgeS005G024082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082E0LogUp = N3.frac (1460747980595) (1099511627776) := by simp only [q11EdgeS005G024082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082E0LogY = N3.frac (180618176409) (1280129804185) := by simp only [q11EdgeS005G024082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082E0LogH0 = N3.frac (83280858262189640453760788535345153482843141679259134534668693016860352386414737501399470451518459785179160754553626766612) (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375) := by simp only [q11EdgeS005G024082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082E0LogP6 = N3.frac (1205417349367448208490923556700550854277878934468981543584385199741938544677015800822622907393984001908844763855646941989252027377227681) (19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625) := by simp only [q11EdgeS005G024082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (730373990297 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1280129804185 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1280129804185 ≤ (180618176409 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G024082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (180618176409 : Int) * (83280858262189640453760788535345153482843141679259134534668693016860352386414737501399470451518459785179160754553626766612 : Int) * (105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375 : Int) = (15042036749093093654089648911163915663467343318700206857807454121688749538647361193065197438391544051399461900836536509382670487256308 : Int) * 1280129804185 * 82725257965263245116158433627611126101350580691466631220238485876198139286171122796851308289150803731766765715204521484375 := by decide +kernel
  have hBridge21 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0) = N3.frac (15042036749093093654089648911163915663467343318700206857807454121688749538647361193065197438391544051399461900836536509382670487256308) (105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (15042036749093093654089648911163915663467343318700206857807454121688749538647361193065197438391544051399461900836536509382670487256308 : Int) * (105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375 : Int) = (30084073498186187308179297822327831326934686637400413715614908243377499077294722386130394876783088102798923801673073018765340974512616 : Int) * 1 * 105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0)) = N3.frac (30084073498186187308179297822327831326934686637400413715614908243377499077294722386130394876783088102798923801673073018765340974512616) (105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (24791460768398586984197139804624427447772405079838709709432057087331426019837819364704137346289269563998422408375824724311547665838913435194786459713134765625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (180618176409 : Int) * (1205417349367448208490923556700550854277878934468981543584385199741938544677015800822622907393984001908844763855646941989252027377227681 : Int) * (24791460768398586984197139804624427447772405079838709709432057087331426019837819364704137346289269563998422408375824724311547665838913435194786459713134765625 : Int) = (217720283454518945083384642639473808185437589692263459177689608184798157338109967840660911605771072922095516295475186379036112062781006876215977529 : Int) * 1280129804185 * 19366364791562816779600593300769925427913846833359602058964741286831994485595072032921006048382639988161414614299506630865176652920781269775390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) = N3.frac (217720283454518945083384642639473808185437589692263459177689608184798157338109967840660911605771072922095516295475186379036112062781006876215977529) (24791460768398586984197139804624427447772405079838709709432057087331426019837819364704137346289269563998422408375824724311547665838913435194786459713134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1280129804185 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (180618176409 : Int) * (180618176409 : Int) * (1638732315562726443514225 : Int) = (32622925649312644135281 : Int) * 1280129804185 * 1280129804185 := by decide +kernel
  have hBridge36 : (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) = N3.frac (32622925649312644135281) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G024082E0LogY ^ 2) = (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogY) := pow_two q11EdgeS005G024082E0LogY
  have hBridge38 : (q11EdgeS005G024082E0LogY ^ 2) = N3.frac (32622925649312644135281) (1638732315562726443514225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1638732315562726443514225 - (32622925649312644135281 : Int) * 1) * (1638732315562726443514225 : Int) = (1606109389913413799378944 : Int) * 1 * 1638732315562726443514225 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2)) = N3.frac (1606109389913413799378944) (1638732315562726443514225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24791460768398586984197139804624427447772405079838709709432057087331426019837819364704137346289269563998422408375824724311547665838913435194786459713134765625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1638732315562726443514225 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (24297926849707544493845222746134590912006097782619936011224072135491177465261404298312934173403263490857428569777890155447610304811883801971418726400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1606109389913413799378944 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (217720283454518945083384642639473808185437589692263459177689608184798157338109967840660911605771072922095516295475186379036112062781006876215977529 : Int) * 1638732315562726443514225 * (24297926849707544493845222746134590912006097782619936011224072135491177465261404298312934173403263490857428569777890155447610304811883801971418726400000000000 : Int) = (217720283454518945083384642639473808185437589692263459177689608184798157338109967840660911605771072922095516295475186379036112062781006876215977529 : Int) * 24791460768398586984197139804624427447772405079838709709432057087331426019837819364704137346289269563998422408375824724311547665838913435194786459713134765625 * (1606109389913413799378944 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2))) = N3.frac (217720283454518945083384642639473808185437589692263459177689608184798157338109967840660911605771072922095516295475186379036112062781006876215977529) (24297926849707544493845222746134590912006097782619936011224072135491177465261404298312934173403263490857428569777890155447610304811883801971418726400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (24297926849707544493845222746134590912006097782619936011224072135491177465261404298312934173403263490857428569777890155447610304811883801971418726400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (217720283454518945083384642639473808185437589692263459177689608184798157338109967840660911605771072922095516295475186379036112062781006876215977529 : Int) * (12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 : Int) = (217720283454518945083384642639473808185437589692263459177689608184798157338109967840660911605771072922095516295475186379036112062781006876215977529 : Int) * 1 * 24297926849707544493845222746134590912006097782619936011224072135491177465261404298312934173403263490857428569777890155447610304811883801971418726400000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2)))) = N3.frac (217720283454518945083384642639473808185437589692263459177689608184798157338109967840660911605771072922095516295475186379036112062781006876215977529) (12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G024082E0LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G024082E0LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G024082E0LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G024082E0LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1460747980595 : Int) * 549755813888 - (730373990297 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G024082E0LogUp - q11EdgeS005G024082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1460747980594 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (730373990297 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1460747980594 : Int) = (1 : Int) * 1099511627776 * (730373990297 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G024082E0LogUp - q11EdgeS005G024082E0LogDown) / q11EdgeS005G024082E0LogDown) = N3.frac (1) (1460747980594) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((30084073498186187308179297822327831326934686637400413715614908243377499077294722386130394876783088102798923801673073018765340974512616 : Int) * 12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 - (217720283454518945083384642639473808185437589692263459177689608184798157338109967840660911605771072922095516295475186379036112062781006876215977529 : Int) * 105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375) * (12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 : Int) = (3451308066373859558013556114491921535257220196661166973295584062774930368533182139604870076272974523535794816797879808329263877201476147053973859140490648007 : Int) * 105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375 * 12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2))))) = N3.frac (3451308066373859558013556114491921535257220196661166973295584062774930368533182139604870076272974523535794816797879808329263877201476147053973859140490648007) (12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G024082E0LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((3451308066373859558013556114491921535257220196661166973295584062774930368533182139604870076272974523535794816797879808329263877201476147053973859140490648007 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000) * (118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000 : Int) = (-48532340608295211634187755167902197108308982417973793678521140604407473782698659463870580582745044655912837905646307742030560902068719063148413976077727310217224049 : Int) * 12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2))))) + ((q11EdgeS005G024082E0LogK : Rat) * L2.hi)) = N3.frac (-48532340608295211634187755167902197108308982417973793678521140604407473782698659463870580582745044655912837905646307742030560902068719063148413976077727310217224049) (118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (347113240710107778483503182087637013028658539751713371588915316221302535218020061404470488191475192726534693853969859363537290068741197171020267520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((30084073498186187308179297822327831326934686637400413715614908243377499077294722386130394876783088102798923801673073018765340974512616 : Int) * 12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 + (217720283454518945083384642639473808185437589692263459177689608184798157338109967840660911605771072922095516295475186379036112062781006876215977529 : Int) * 105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375) * (347113240710107778483503182087637013028658539751713371588915316221302535218020061404470488191475192726534693853969859363537290068741197171020267520000000000 : Int) = (98608801908837146426359828704534023443890508943772632933717456603723130997222241550888286055837038478495341789773452597720407141701382033701024939797788659 : Int) * 105899068280226049502525553219150150065449261324603220524425500533698412196667595104334854814751685741081957059095535565019594287109375 * 12148963424853772246922611373067295456003048891309968005612036067745588732630702149156467086701631745428714284888945077723805152405941900985709363200000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2))))) = N3.frac (98608801908837146426359828704534023443890508943772632933717456603723130997222241550888286055837038478495341789773452597720407141701382033701024939797788659) (347113240710107778483503182087637013028658539751713371588915316221302535218020061404470488191475192726534693853969859363537290068741197171020267520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (347113240710107778483503182087637013028658539751713371588915316221302535218020061404470488191475192726534693853969859363537290068741197171020267520000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1460747980594 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2429792684970754449384522274613459091200609778261993601122407213549117746526140429831293417340326349085742856977789015544761030481188380197141872640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((98608801908837146426359828704534023443890508943772632933717456603723130997222241550888286055837038478495341789773452597720407141701382033701024939797788659 : Int) * 1460747980594 + (1 : Int) * 347113240710107778483503182087637013028658539751713371588915316221302535218020061404470488191475192726534693853969859363537290068741197171020267520000000000) * (2429792684970754449384522274613459091200609778261993601122407213549117746526140429831293417340326349085742856977789015544761030481188380197141872640000000000 : Int) = (690261613363523414369443845397477590193562458297177241825390071782006816615684980826729782381372962274769396198791554348063848079558091293049385138584520613 : Int) * 347113240710107778483503182087637013028658539751713371588915316221302535218020061404470488191475192726534693853969859363537290068741197171020267520000000000 * 1460747980594 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2))))) + ((q11EdgeS005G024082E0LogUp - q11EdgeS005G024082E0LogDown) / q11EdgeS005G024082E0LogDown)) = N3.frac (690261613363523414369443845397477590193562458297177241825390071782006816615684980826729782381372962274769396198791554348063848079558091293049385138584520613) (2429792684970754449384522274613459091200609778261993601122407213549117746526140429831293417340326349085742856977789015544761030481188380197141872640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G024082E0LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2429792684970754449384522274613459091200609778261993601122407213549117746526140429831293417340326349085742856977789015544761030481188380197141872640000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((690261613363523414369443845397477590193562458297177241825390071782006816615684980826729782381372962274769396198791554348063848079558091293049385138584520613 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 2429792684970754449384522274613459091200609778261993601122407213549117746526140429831293417340326349085742856977789015544761030481188380197141872640000000000) * (118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000 : Int) = (-48532340603961642163037246613992820272786377865261034583917924344383902664037968051795146751040738113069003615775413258080521082916343531029303900835169722727129231 : Int) * 2429792684970754449384522274613459091200609778261993601122407213549117746526140429831293417340326349085742856977789015544761030481188380197141872640000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2))))) + ((q11EdgeS005G024082E0LogUp - q11EdgeS005G024082E0LogDown) / q11EdgeS005G024082E0LogDown)) + ((q11EdgeS005G024082E0LogK : Rat) * L2.lo)) = N3.frac (-48532340603961642163037246613992820272786377865261034583917924344383902664037968051795146751040738113069003615775413258080521082916343531029303900835169722727129231) (118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-449771357925 : Int) * 118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000 ≤ (-48532340608295211634187755167902197108308982417973793678521140604407473782698659463870580582745044655912837905646307742030560902068719063148413976077727310217224049 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-48532340608295211634187755167902197108308982417973793678521140604407473782698659463870580582745044655912837905646307742030560902068719063148413976077727310217224049 : Int) * 1099511627776 < ((-449771357925 : Int)+1) * 118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2))))) + ((q11EdgeS005G024082E0LogK : Rat) * L2.hi))) = N3.frac (-449771357925) 1099511627776 := root129_rdn_cert (-449771357925 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-449771357884 : Int)-1) * 118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000 < (-48532340603961642163037246613992820272786377865261034583917924344383902664037968051795146751040738113069003615775413258080521082916343531029303900835169722727129231 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-48532340603961642163037246613992820272786377865261034583917924344383902664037968051795146751040738113069003615775413258080521082916343531029303900835169722727129231 : Int) * 1099511627776 ≤ (-449771357884 : Int) * 118642220945837619598853626690110307187529774329198906304805039724078014967096700675356123893570622513952287938368604274646534691464276376813568000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2))))) + ((q11EdgeS005G024082E0LogUp - q11EdgeS005G024082E0LogDown) / q11EdgeS005G024082E0LogDown)) + ((q11EdgeS005G024082E0LogK : Rat) * L2.lo))) = N3.frac (-449771357884) 1099511627776 := root129_rup_cert (-449771357884 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G024082E0LogPositive.lo = N3.frac (-449771357925) (1099511627776) := by simp only [q11EdgeS005G024082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G024082E0LogPositive.hi = N3.frac (-112442839471) (274877906944) := by simp only [q11EdgeS005G024082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-449771357925 : Int) * 1099511627776 = (-449771357925 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2))))) + ((q11EdgeS005G024082E0LogK : Rat) * L2.hi))) = q11EdgeS005G024082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-449771357884 : Int) * 274877906944 = (-112442839471 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082E0LogY * q11EdgeS005G024082E0LogP6) / ((1 : Rat) - (q11EdgeS005G024082E0LogY ^ 2))))) + ((q11EdgeS005G024082E0LogUp - q11EdgeS005G024082E0LogDown) / q11EdgeS005G024082E0LogDown)) + ((q11EdgeS005G024082E0LogK : Rat) * L2.lo))) = q11EdgeS005G024082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G024082E0LogValue : QI := ⟨((-449771357925 : Rat) / 1099511627776), ((-112442839471 : Rat) / 274877906944)⟩
theorem q11EdgeS005G024082E0LogValue_exact : logI q11EdgeS005G024082E0LogArgument = q11EdgeS005G024082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082E0LogArgument q11EdgeS005G024082E0LogK q11EdgeS005G024082E0LogPositive q11EdgeS005G024082E0LogValue q11EdgeS005G024082E0LogK_exact q11EdgeS005G024082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E0LogArgument = N3.frac (873585147699373665535380994287722382717378161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (873585147699373665535380994287722382717378161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082E0LogPositive.lo = N3.frac (-449771357925) (1099511627776) := by simp only [q11EdgeS005G024082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082E0LogPositive.hi = N3.frac (-112442839471) (274877906944) := by simp only [q11EdgeS005G024082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082E0LogValue.lo = N3.frac (-449771357925) (1099511627776) := by simp only [q11EdgeS005G024082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082E0LogValue.hi = N3.frac (-112442839471) (274877906944) := by simp only [q11EdgeS005G024082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-449771357925 : Int) * 1099511627776 = (-449771357925 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082E0LogPositive.lo = q11EdgeS005G024082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-112442839471 : Int) * 274877906944 = (-112442839471 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082E0LogPositive.hi = q11EdgeS005G024082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082E0AtanMagnitude : Rat := ((7336094791952489209369 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082E0AtanReduced : Rat := ((7336094791952489209369 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082E0AtanRatio : Rat := ((712808115859956837476 : Rat) / 121862378999752489209369)
def q11EdgeS005G024082E0AtanDown : Rat := ((6431359851 : Rat) / 1099511627776)
def q11EdgeS005G024082E0AtanUp : Rat := ((1607839963 : Rat) / 274877906944)
def q11EdgeS005G024082E0AtanIndex : Nat := 1
theorem q11EdgeS005G024082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082E0AtanArgument = q11EdgeS005G024082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082E0AtanArgument = N3.frac (7336094791952489209369) (28631571051950000000000) := by simp only [q11EdgeS005G024082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 28631571051950000000000 ≤ (7336094791952489209369 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G024082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082E0AtanMagnitude = N3.frac (7336094791952489209369) (28631571051950000000000) := by simp only [q11EdgeS005G024082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7336094791952489209369 : Int) * 28631571051950000000000 = (7336094791952489209369 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082E0AtanArgument = q11EdgeS005G024082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082E0AtanMagnitude = q11EdgeS005G024082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G024082E0AtanMagnitude = N3.frac (7336094791952489209369) (28631571051950000000000) := by simp only [q11EdgeS005G024082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (7336094791952489209369 : Int) * 1 ≤ (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082E0AtanReduced = N3.frac (7336094791952489209369) (28631571051950000000000) := by simp only [q11EdgeS005G024082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7336094791952489209369 : Int) * 28631571051950000000000 = (7336094791952489209369 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082E0AtanMagnitude = q11EdgeS005G024082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082E0AtanIndex_exact : atIdx q11EdgeS005G024082E0AtanReduced = q11EdgeS005G024082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G024082E0AtanReduced = N3.frac (7336094791952489209369) (28631571051950000000000) := by simp only [q11EdgeS005G024082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 28631571051950000000000 ≤ (7336094791952489209369 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (7336094791952489209369 : Int) * 8 < (3 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G024082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G024082E0AtanIndex]
theorem q11EdgeS005G024082E0AtanRatio_exact : (q11EdgeS005G024082E0AtanReduced - (q11EdgeS005G024082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082E0AtanReduced * ((q11EdgeS005G024082E0AtanIndex : Rat) / 4)) = q11EdgeS005G024082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G024082E0AtanReduced = N3.frac (7336094791952489209369) (28631571051950000000000) := by simp only [q11EdgeS005G024082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G024082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G024082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G024082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((7336094791952489209369 : Int) * 4 - (1 : Int) * 28631571051950000000000) * (28631571051950000000000 : Int) = (178202028964989209369 : Int) * 28631571051950000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082E0AtanReduced - ((q11EdgeS005G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (178202028964989209369) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (7336094791952489209369 : Int) * (1 : Int) * (114526284207800000000000 : Int) = (7336094791952489209369 : Int) * 28631571051950000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082E0AtanReduced * ((q11EdgeS005G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (7336094791952489209369) (114526284207800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 114526284207800000000000 + (7336094791952489209369 : Int) * 1) * (114526284207800000000000 : Int) = (121862378999752489209369 : Int) * 1 * 114526284207800000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082E0AtanReduced * ((q11EdgeS005G024082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (121862378999752489209369) (114526284207800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (121862378999752489209369 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (121862378999752489209369 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (178202028964989209369 : Int) * 114526284207800000000000 * (121862378999752489209369 : Int) = (712808115859956837476 : Int) * 28631571051950000000000 * (121862378999752489209369 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082E0AtanReduced - ((q11EdgeS005G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082E0AtanReduced * ((q11EdgeS005G024082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (712808115859956837476) (121862378999752489209369) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082E0AtanRatio = N3.frac (712808115859956837476) (121862378999752489209369) := by simp only [q11EdgeS005G024082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (121862378999752489209369 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (121862378999752489209369 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (712808115859956837476 : Int) * 121862378999752489209369 = (712808115859956837476 : Int) * 121862378999752489209369 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082E0AtanReduced - ((q11EdgeS005G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082E0AtanReduced * ((q11EdgeS005G024082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082E0AtanDown_exact : rdn q11EdgeS005G024082E0AtanRatio = q11EdgeS005G024082E0AtanDown := by
  have hBridge1 : q11EdgeS005G024082E0AtanRatio = N3.frac (712808115859956837476) (121862378999752489209369) := by simp only [q11EdgeS005G024082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (121862378999752489209369 : Nat) := by decide +kernel
  have hInt3 : (6431359851 : Int) * 121862378999752489209369 ≤ (712808115859956837476 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (712808115859956837476 : Int) * 1099511627776 < ((6431359851 : Int)+1) * 121862378999752489209369 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082E0AtanRatio) = N3.frac (6431359851) 1099511627776 := root129_rdn_cert (6431359851 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6431359851 : Int) * 1099511627776 = (6431359851 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082E0AtanRatio) = q11EdgeS005G024082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082E0AtanUp_exact : rup q11EdgeS005G024082E0AtanRatio = q11EdgeS005G024082E0AtanUp := by
  have hBridge1 : q11EdgeS005G024082E0AtanRatio = N3.frac (712808115859956837476) (121862378999752489209369) := by simp only [q11EdgeS005G024082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (121862378999752489209369 : Nat) := by decide +kernel
  have hInt3 : ((6431359852 : Int)-1) * 121862378999752489209369 < (712808115859956837476 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (712808115859956837476 : Int) * 1099511627776 ≤ (6431359852 : Int) * 121862378999752489209369 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082E0AtanRatio) = N3.frac (6431359852) 1099511627776 := root129_rup_cert (6431359852 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082E0AtanUp = N3.frac (1607839963) (274877906944) := by simp only [q11EdgeS005G024082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (6431359852 : Int) * 274877906944 = (1607839963 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082E0AtanRatio) = q11EdgeS005G024082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082E0AtanH0 : Rat := ((142022123586686702600176419572811709955000392149004288999857378877643610066371646412972100682270725263922506193875604115331 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G024082E0AtanH1 : Rat := ((117476875361040852530206164283960820844066349620049322330068276773571656066416274956871548920457647 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G024082E0AtanH2 : Rat := ((19434842751486914373643999882293773729070338655478931554907657790786493811 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G024082E0AtanH3 : Rat := ((16076090210096819084567296277005811008715539680215 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G024082E0AtanH4 : Rat := ((13297811754255123429088127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082E0AtanP1 : Rat := ((41362389533054742201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082E0AtanP2 : Rat := ((1710847267884156494572314560974570324401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082E0AtanP3 : Rat := ((70764731125786937192650690447979390917908433579319994746601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082E0AtanP4 : Rat := ((2926998374026682734460422107909700299721903123195176793935018474323070376008801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082E0AtanP5 : Rat := ((121067646909109511331875223644579046239960245057345326802414784154786321743308911655740552362111001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082E0AtanP6 : Rat := ((5007647171304918563325996141338911745586526145205711528065604081654616483726583768191947609233168285667810238201053201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082E0AtanH6_exact : hsum (-q11EdgeS005G024082E0AtanDown ^ 2) 6 0 = q11EdgeS005G024082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge8 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (-41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082E0AtanH5_exact : hsum (-q11EdgeS005G024082E0AtanDown ^ 2) 5 1 = q11EdgeS005G024082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge8 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (-41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-41362389533054742201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH6)) = q11EdgeS005G024082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E0AtanDown ^ 2) 5 0 q11EdgeS005G024082E0AtanH6 q11EdgeS005G024082E0AtanH5 q11EdgeS005G024082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_338c47c0fa27aae5 : q11EdgeS005G024082E0AtanH4 = N3.frac (13297811754255123429088127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanH4_exact : hsum (-q11EdgeS005G024082E0AtanDown ^ 2) 4 2 = q11EdgeS005G024082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge8 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (-41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E0AtanH4 = N3.frac (13297811754255123429088127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_338c47c0fa27aae5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-41362389533054742201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-41362389533054742201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH5) = N3.frac (-41362389533054742201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-41362389533054742201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297811754255123429088127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH5)) = N3.frac (13297811754255123429088127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297811754255123429088127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297811754255123429088127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH5)) = q11EdgeS005G024082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E0AtanDown ^ 2) 4 1 q11EdgeS005G024082E0AtanH5 q11EdgeS005G024082E0AtanH4 q11EdgeS005G024082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c4598db7dd03888 : q11EdgeS005G024082E0AtanH3 = N3.frac (16076090210096819084567296277005811008715539680215) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanH3_exact : hsum (-q11EdgeS005G024082E0AtanDown ^ 2) 3 3 = q11EdgeS005G024082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge8 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (-41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E0AtanH3 = N3.frac (16076090210096819084567296277005811008715539680215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c4598db7dd03888
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E0AtanH4 = N3.frac (13297811754255123429088127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_338c47c0fa27aae5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-41362389533054742201 : Int) * (13297811754255123429088127 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-61114363301859381890983267614601071388327503 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH4) = N3.frac (-61114363301859381890983267614601071388327503) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-61114363301859381890983267614601071388327503 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076090210096819084567296277005811008715539680215 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH4)) = N3.frac (16076090210096819084567296277005811008715539680215) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076090210096819084567296277005811008715539680215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076090210096819084567296277005811008715539680215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH4)) = q11EdgeS005G024082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E0AtanDown ^ 2) 3 2 q11EdgeS005G024082E0AtanH4 q11EdgeS005G024082E0AtanH3 q11EdgeS005G024082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d65596ff8d8477f : q11EdgeS005G024082E0AtanH2 = N3.frac (19434842751486914373643999882293773729070338655478931554907657790786493811) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanH2_exact : hsum (-q11EdgeS005G024082E0AtanDown ^ 2) 2 4 = q11EdgeS005G024082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge8 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (-41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E0AtanH2 = N3.frac (19434842751486914373643999882293773729070338655478931554907657790786493811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d65596ff8d8477f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E0AtanH3 = N3.frac (16076090210096819084567296277005811008715539680215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2c4598db7dd03888
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-41362389533054742201 : Int) * (16076090210096819084567296277005811008715539680215 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-94992215062650354454525175665989006396842030575396886002084686464745 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH3) = N3.frac (-94992215062650354454525175665989006396842030575396886002084686464745) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-94992215062650354454525175665989006396842030575396886002084686464745 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19434842751486914373643999882293773729070338655478931554907657790786493811 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH3)) = N3.frac (19434842751486914373643999882293773729070338655478931554907657790786493811) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19434842751486914373643999882293773729070338655478931554907657790786493811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19434842751486914373643999882293773729070338655478931554907657790786493811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH3)) = q11EdgeS005G024082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E0AtanDown ^ 2) 2 3 q11EdgeS005G024082E0AtanH3 q11EdgeS005G024082E0AtanH2 q11EdgeS005G024082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bb274e9d43fa40f6 : q11EdgeS005G024082E0AtanH1 = N3.frac (117476875361040852530206164283960820844066349620049322330068276773571656066416274956871548920457647) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanH1_exact : hsum (-q11EdgeS005G024082E0AtanDown ^ 2) 1 5 = q11EdgeS005G024082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge8 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (-41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E0AtanH1 = N3.frac (117476875361040852530206164283960820844066349620049322330068276773571656066416274956871548920457647) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb274e9d43fa40f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E0AtanH2 = N3.frac (19434842751486914373643999882293773729070338655478931554907657790786493811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d65596ff8d8477f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-41362389533054742201 : Int) * (19434842751486914373643999882293773729070338655478931554907657790786493811 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-803871536400667173343185121515153027466369855526672339670552216809617172985098130455287018011 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH2) = N3.frac (-803871536400667173343185121515153027466369855526672339670552216809617172985098130455287018011) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-803871536400667173343185121515153027466369855526672339670552216809617172985098130455287018011 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117476875361040852530206164283960820844066349620049322330068276773571656066416274956871548920457647 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH2)) = N3.frac (117476875361040852530206164283960820844066349620049322330068276773571656066416274956871548920457647) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117476875361040852530206164283960820844066349620049322330068276773571656066416274956871548920457647 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117476875361040852530206164283960820844066349620049322330068276773571656066416274956871548920457647 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH2)) = q11EdgeS005G024082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E0AtanDown ^ 2) 1 4 q11EdgeS005G024082E0AtanH2 q11EdgeS005G024082E0AtanH1 q11EdgeS005G024082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f03b4a2000068484 : q11EdgeS005G024082E0AtanH0 = N3.frac (142022123586686702600176419572811709955000392149004288999857378877643610066371646412972100682270725263922506193875604115331) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanH0_exact : hsum (-q11EdgeS005G024082E0AtanDown ^ 2) 0 6 = q11EdgeS005G024082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge8 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (-41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082E0AtanH0 = N3.frac (142022123586686702600176419572811709955000392149004288999857378877643610066371646412972100682270725263922506193875604115331) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f03b4a2000068484
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082E0AtanH1 = N3.frac (117476875361040852530206164283960820844066349620049322330068276773571656066416274956871548920457647) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bb274e9d43fa40f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-41362389533054742201 : Int) * (117476875361040852530206164283960820844066349620049322330068276773571656066416274956871548920457647 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-1619708093269830899134887353943133133426456603004205828885732092009144554619291658393748136855465052168264625508020349 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH1) = N3.frac (-1619708093269830899134887353943133133426456603004205828885732092009144554619291658393748136855465052168264625508020349) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-1619708093269830899134887353943133133426456603004205828885732092009144554619291658393748136855465052168264625508020349 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (142022123586686702600176419572811709955000392149004288999857378877643610066371646412972100682270725263922506193875604115331 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH1)) = N3.frac (142022123586686702600176419572811709955000392149004288999857378877643610066371646412972100682270725263922506193875604115331) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (142022123586686702600176419572811709955000392149004288999857378877643610066371646412972100682270725263922506193875604115331 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (142022123586686702600176419572811709955000392149004288999857378877643610066371646412972100682270725263922506193875604115331 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082E0AtanDown ^ 2)) * q11EdgeS005G024082E0AtanH1)) = q11EdgeS005G024082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082E0AtanDown ^ 2) 0 5 q11EdgeS005G024082E0AtanH1 q11EdgeS005G024082E0AtanH0 q11EdgeS005G024082E0AtanH1_exact hBridge33
theorem q11EdgeS005G024082E0AtanP0_exact : (q11EdgeS005G024082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G024082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_83f42ac944c03f9f : q11EdgeS005G024082E0AtanP1 = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanP1_exact : (q11EdgeS005G024082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G024082E0AtanP1 = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83f42ac944c03f9f
  have hBridge2 : q11EdgeS005G024082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge10 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (41362389533054742201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E0AtanP0 * (q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41362389533054742201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (41362389533054742201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E0AtanP0 * (q11EdgeS005G024082E0AtanDown ^ 2)) = q11EdgeS005G024082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0AtanDown ^ 2) 0 q11EdgeS005G024082E0AtanP0 q11EdgeS005G024082E0AtanP1 q11EdgeS005G024082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8af5a3208d5655ef : q11EdgeS005G024082E0AtanP2 = N3.frac (1710847267884156494572314560974570324401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanP2_exact : (q11EdgeS005G024082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G024082E0AtanP2 = N3.frac (1710847267884156494572314560974570324401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8af5a3208d5655ef
  have hBridge2 : q11EdgeS005G024082E0AtanP1 = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83f42ac944c03f9f
  have hBridge3 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge10 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41362389533054742201 : Int) * (41362389533054742201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1710847267884156494572314560974570324401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E0AtanP1 * (q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (1710847267884156494572314560974570324401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1710847267884156494572314560974570324401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1710847267884156494572314560974570324401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E0AtanP1 * (q11EdgeS005G024082E0AtanDown ^ 2)) = q11EdgeS005G024082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0AtanDown ^ 2) 1 q11EdgeS005G024082E0AtanP1 q11EdgeS005G024082E0AtanP2 q11EdgeS005G024082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b410da84bf19e3a : q11EdgeS005G024082E0AtanP3 = N3.frac (70764731125786937192650690447979390917908433579319994746601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanP3_exact : (q11EdgeS005G024082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G024082E0AtanP3 = N3.frac (70764731125786937192650690447979390917908433579319994746601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b410da84bf19e3a
  have hBridge2 : q11EdgeS005G024082E0AtanP2 = N3.frac (1710847267884156494572314560974570324401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8af5a3208d5655ef
  have hBridge3 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge10 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1710847267884156494572314560974570324401 : Int) * (41362389533054742201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (70764731125786937192650690447979390917908433579319994746601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E0AtanP2 * (q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (70764731125786937192650690447979390917908433579319994746601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70764731125786937192650690447979390917908433579319994746601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (70764731125786937192650690447979390917908433579319994746601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E0AtanP2 * (q11EdgeS005G024082E0AtanDown ^ 2)) = q11EdgeS005G024082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0AtanDown ^ 2) 2 q11EdgeS005G024082E0AtanP2 q11EdgeS005G024082E0AtanP3 q11EdgeS005G024082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa1af35693cef7d6 : q11EdgeS005G024082E0AtanP4 = N3.frac (2926998374026682734460422107909700299721903123195176793935018474323070376008801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanP4_exact : (q11EdgeS005G024082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G024082E0AtanP4 = N3.frac (2926998374026682734460422107909700299721903123195176793935018474323070376008801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa1af35693cef7d6
  have hBridge2 : q11EdgeS005G024082E0AtanP3 = N3.frac (70764731125786937192650690447979390917908433579319994746601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b410da84bf19e3a
  have hBridge3 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge10 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (70764731125786937192650690447979390917908433579319994746601 : Int) * (41362389533054742201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2926998374026682734460422107909700299721903123195176793935018474323070376008801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E0AtanP3 * (q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (2926998374026682734460422107909700299721903123195176793935018474323070376008801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2926998374026682734460422107909700299721903123195176793935018474323070376008801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2926998374026682734460422107909700299721903123195176793935018474323070376008801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E0AtanP3 * (q11EdgeS005G024082E0AtanDown ^ 2)) = q11EdgeS005G024082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0AtanDown ^ 2) 3 q11EdgeS005G024082E0AtanP3 q11EdgeS005G024082E0AtanP4 q11EdgeS005G024082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_06a60e77c0ba1f8d : q11EdgeS005G024082E0AtanP5 = N3.frac (121067646909109511331875223644579046239960245057345326802414784154786321743308911655740552362111001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanP5_exact : (q11EdgeS005G024082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G024082E0AtanP5 = N3.frac (121067646909109511331875223644579046239960245057345326802414784154786321743308911655740552362111001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06a60e77c0ba1f8d
  have hBridge2 : q11EdgeS005G024082E0AtanP4 = N3.frac (2926998374026682734460422107909700299721903123195176793935018474323070376008801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa1af35693cef7d6
  have hBridge3 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge10 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2926998374026682734460422107909700299721903123195176793935018474323070376008801 : Int) * (41362389533054742201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (121067646909109511331875223644579046239960245057345326802414784154786321743308911655740552362111001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E0AtanP4 * (q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (121067646909109511331875223644579046239960245057345326802414784154786321743308911655740552362111001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121067646909109511331875223644579046239960245057345326802414784154786321743308911655740552362111001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (121067646909109511331875223644579046239960245057345326802414784154786321743308911655740552362111001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E0AtanP4 * (q11EdgeS005G024082E0AtanDown ^ 2)) = q11EdgeS005G024082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0AtanDown ^ 2) 4 q11EdgeS005G024082E0AtanP4 q11EdgeS005G024082E0AtanP5 q11EdgeS005G024082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2bb99c97394e5b4c : q11EdgeS005G024082E0AtanP6 = N3.frac (5007647171304918563325996141338911745586526145205711528065604081654616483726583768191947609233168285667810238201053201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanP6_exact : (q11EdgeS005G024082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G024082E0AtanP6 = N3.frac (5007647171304918563325996141338911745586526145205711528065604081654616483726583768191947609233168285667810238201053201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2bb99c97394e5b4c
  have hBridge2 : q11EdgeS005G024082E0AtanP5 = N3.frac (121067646909109511331875223644579046239960245057345326802414784154786321743308911655740552362111001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06a60e77c0ba1f8d
  have hBridge3 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6431359851 : Int) * (6431359851 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (41362389533054742201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082E0AtanDown ^ 2) = (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanDown) := pow_two q11EdgeS005G024082E0AtanDown
  have hBridge10 : (q11EdgeS005G024082E0AtanDown ^ 2) = N3.frac (41362389533054742201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (121067646909109511331875223644579046239960245057345326802414784154786321743308911655740552362111001 : Int) * (41362389533054742201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5007647171304918563325996141338911745586526145205711528065604081654616483726583768191947609233168285667810238201053201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082E0AtanP5 * (q11EdgeS005G024082E0AtanDown ^ 2)) = N3.frac (5007647171304918563325996141338911745586526145205711528065604081654616483726583768191947609233168285667810238201053201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5007647171304918563325996141338911745586526145205711528065604081654616483726583768191947609233168285667810238201053201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5007647171304918563325996141338911745586526145205711528065604081654616483726583768191947609233168285667810238201053201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082E0AtanP5 * (q11EdgeS005G024082E0AtanDown ^ 2)) = q11EdgeS005G024082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082E0AtanDown ^ 2) 5 q11EdgeS005G024082E0AtanP5 q11EdgeS005G024082E0AtanP6 q11EdgeS005G024082E0AtanP5_exact hBridge19
def q11EdgeS005G024082E0AtanSeries : QI := ⟨((14354954415590937037701335528555628364175832598678137858331958579892869996147528688201111550993111328101200404830589578148465290096334650557084880636808758323 : Rat) / (715 * 2 ^ 520)), ((14354954417822987251177269977536128289683405485258320917216092775062893398931828499781032405708805063038211192105043932607210920563329836963606007141713869773 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G024082E0AtanShifted : QI := ⟨((58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923 : Rat) / (68187713623046875 * 2 ^ 520)), ((58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G024082E0AtanPositive : QI := ⟨((58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923 : Rat) / (68187713623046875 * 2 ^ 520)), ((58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G024082E0AtanValue : QI := ⟨((275788175169 : Rat) / 1099511627776), ((275788175171 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7b4e862abead7816 : q11EdgeS005G024082E0AtanSeries.lo = N3.frac (14354954415590937037701335528555628364175832598678137858331958579892869996147528688201111550993111328101200404830589578148465290096334650557084880636808758323) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d948e5d0e57cbc5b : q11EdgeS005G024082E0AtanSeries.hi = N3.frac (14354954417822987251177269977536128289683405485258320917216092775062893398931828499781032405708805063038211192105043932607210920563329836963606007141713869773) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanSeries_exact : atser q11EdgeS005G024082E0AtanRatio = q11EdgeS005G024082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082E0AtanRatio q11EdgeS005G024082E0AtanDown q11EdgeS005G024082E0AtanUp q11EdgeS005G024082E0AtanH0 q11EdgeS005G024082E0AtanP6 q11EdgeS005G024082E0AtanSeries
    q11EdgeS005G024082E0AtanDown_exact q11EdgeS005G024082E0AtanUp_exact q11EdgeS005G024082E0AtanH0_exact q11EdgeS005G024082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E0AtanDown = N3.frac (6431359851) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082E0AtanUp = N3.frac (1607839963) (274877906944) := by simp only [q11EdgeS005G024082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082E0AtanH0 = N3.frac (142022123586686702600176419572811709955000392149004288999857378877643610066371646412972100682270725263922506193875604115331) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f03b4a2000068484
  have hBridge7 : q11EdgeS005G024082E0AtanP6 = N3.frac (5007647171304918563325996141338911745586526145205711528065604081654616483726583768191947609233168285667810238201053201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2bb99c97394e5b4c
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6431359851 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G024082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (6431359851 : Int) * (142022123586686702600176419572811709955000392149004288999857378877643610066371646412972100682270725263922506193875604115331 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (913395383589176977218351930357511802587246538756361793900483691239772555267562051985156933911085649975042585110590382395710166975681 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanH0) = N3.frac (913395383589176977218351930357511802587246538756361793900483691239772555267562051985156933911085649975042585110590382395710166975681) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6431359851 : Int) * (5007647171304918563325996141338911745586526145205711528065604081654616483726583768191947609233168285667810238201053201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (32205980965504172526999412607987998384597510696837809257488985784815226102241945708137982715517635409970453489053000022826433051 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanP6) = N3.frac (32205980965504172526999412607987998384597510696837809257488985784815226102241945708137982715517635409970453489053000022826433051) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (32205980965504172526999412607987998384597510696837809257488985784815226102241945708137982715517635409970453489053000022826433051 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (32205980965504172526999412607987998384597510696837809257488985784815226102241945708137982715517635409970453489053000022826433051 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanP6) / (13 : Rat)) = N3.frac (32205980965504172526999412607987998384597510696837809257488985784815226102241945708137982715517635409970453489053000022826433051) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((913395383589176977218351930357511802587246538756361793900483691239772555267562051985156933911085649975042585110590382395710166975681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (32205980965504172526999412607987998384597510696837809257488985784815226102241945708137982715517635409970453489053000022826433051 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (14354954415590937037701335528555628364175832598678137858331958579892869996147528688201111550993111328101200404830589578148465290096334650557084880636808758323 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanH0) - ((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanP6) / (13 : Rat))) = N3.frac (14354954415590937037701335528555628364175832598678137858331958579892869996147528688201111550993111328101200404830589578148465290096334650557084880636808758323) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((913395383589176977218351930357511802587246538756361793900483691239772555267562051985156933911085649975042585110590382395710166975681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (32205980965504172526999412607987998384597510696837809257488985784815226102241945708137982715517635409970453489053000022826433051 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (14354954415590937037701335532098286270381291576648073245210638402198596172799687706524899987322786199347814432725767676855405185193084534352914883147716393933 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanH0) + ((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanP6) / (13 : Rat))) = N3.frac (14354954415590937037701335532098286270381291576648073245210638402198596172799687706524899987322786199347814432725767676855405185193084534352914883147716393933) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1607839963 : Int) * 1099511627776 - (6431359851 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G024082E0AtanUp - q11EdgeS005G024082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((14354954415590937037701335532098286270381291576648073245210638402198596172799687706524899987322786199347814432725767676855405185193084534352914883147716393933 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (14354954417822987251177269977536128289683405485258320917216092775062893398931828499781032405708805063038211192105043932607210920563329836963606007141713869773 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanH0) + ((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G024082E0AtanUp - q11EdgeS005G024082E0AtanDown)) = N3.frac (14354954417822987251177269977536128289683405485258320917216092775062893398931828499781032405708805063038211192105043932607210920563329836963606007141713869773) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G024082E0AtanSeries.lo = N3.frac (14354954415590937037701335528555628364175832598678137858331958579892869996147528688201111550993111328101200404830589578148465290096334650557084880636808758323) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b4e862abead7816
  have hBridge52 : q11EdgeS005G024082E0AtanSeries.hi = N3.frac (14354954417822987251177269977536128289683405485258320917216092775062893398931828499781032405708805063038211192105043932607210920563329836963606007141713869773) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d948e5d0e57cbc5b
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (14354954415590937037701335528555628364175832598678137858331958579892869996147528688201111550993111328101200404830589578148465290096334650557084880636808758323 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (14354954415590937037701335528555628364175832598678137858331958579892869996147528688201111550993111328101200404830589578148465290096334650557084880636808758323 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanH0) - ((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanP6) / (13 : Rat))) = q11EdgeS005G024082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (14354954417822987251177269977536128289683405485258320917216092775062893398931828499781032405708805063038211192105043932607210920563329836963606007141713869773 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (14354954417822987251177269977536128289683405485258320917216092775062893398931828499781032405708805063038211192105043932607210920563329836963606007141713869773 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanH0) + ((q11EdgeS005G024082E0AtanDown * q11EdgeS005G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G024082E0AtanUp - q11EdgeS005G024082E0AtanDown)) = q11EdgeS005G024082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1ae56ba7fa784e36 : q11EdgeS005G024082E0AtanShifted.lo = N3.frac (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_137db7453c80b45a : q11EdgeS005G024082E0AtanShifted.hi = N3.frac (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanShifted_exact : atanS q11EdgeS005G024082E0AtanReduced = q11EdgeS005G024082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082E0AtanReduced q11EdgeS005G024082E0AtanRatio q11EdgeS005G024082E0AtanIndex q11EdgeS005G024082E0AtanSeries q11EdgeS005G024082E0AtanShifted
    q11EdgeS005G024082E0AtanIndex_exact q11EdgeS005G024082E0AtanRatio_exact q11EdgeS005G024082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082E0AtanSeries.lo = N3.frac (14354954415590937037701335528555628364175832598678137858331958579892869996147528688201111550993111328101200404830589578148465290096334650557084880636808758323) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b4e862abead7816
  have hBridge9 : q11EdgeS005G024082E0AtanSeries.hi = N3.frac (14354954417822987251177269977536128289683405485258320917216092775062893398931828499781032405708805063038211192105043932607210920563329836963606007141713869773) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d948e5d0e57cbc5b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (14354954415590937037701335528555628364175832598678137858331958579892869996147528688201111550993111328101200404830589578148465290096334650557084880636808758323 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G024082E0AtanSeries.lo) = N3.frac (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (14354954417822987251177269977536128289683405485258320917216092775062893398931828499781032405708805063038211192105043932607210920563329836963606007141713869773 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G024082E0AtanSeries.hi) = N3.frac (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082E0AtanShifted.lo = N3.frac (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae56ba7fa784e36
  have hBridge21 : q11EdgeS005G024082E0AtanShifted.hi = N3.frac (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_137db7453c80b45a
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G024082E0AtanSeries.lo) = q11EdgeS005G024082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G024082E0AtanSeries.hi) = q11EdgeS005G024082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f5e916b6f339313d : q11EdgeS005G024082E0AtanPositive.lo = N3.frac (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a0ccedb6a5dfcfe6 : q11EdgeS005G024082E0AtanPositive.hi = N3.frac (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082E0AtanPositive_exact : atanP q11EdgeS005G024082E0AtanMagnitude = q11EdgeS005G024082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082E0AtanMagnitude q11EdgeS005G024082E0AtanReduced q11EdgeS005G024082E0AtanShifted q11EdgeS005G024082E0AtanPositive
    q11EdgeS005G024082E0AtanReduced_exact q11EdgeS005G024082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E0AtanMagnitude = N3.frac (7336094791952489209369) (28631571051950000000000) := by simp only [q11EdgeS005G024082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (7336094791952489209369 : Int) * 1 ≤ (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082E0AtanShifted.lo = N3.frac (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae56ba7fa784e36
  have hBridge10 : q11EdgeS005G024082E0AtanShifted.hi = N3.frac (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_137db7453c80b45a
  have hBridge11 : q11EdgeS005G024082E0AtanPositive.lo = N3.frac (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5e916b6f339313d
  have hBridge12 : q11EdgeS005G024082E0AtanPositive.hi = N3.frac (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0ccedb6a5dfcfe6
  have hInt13 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt14 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt15 : (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G024082E0AtanShifted.lo = q11EdgeS005G024082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt19 : (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G024082E0AtanShifted.hi = q11EdgeS005G024082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G024082E0AtanValue_exact : atanI q11EdgeS005G024082E0AtanArgument = q11EdgeS005G024082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082E0AtanArgument q11EdgeS005G024082E0AtanMagnitude q11EdgeS005G024082E0AtanPositive q11EdgeS005G024082E0AtanValue
    q11EdgeS005G024082E0AtanMagnitude_exact q11EdgeS005G024082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E0AtanArgument = N3.frac (7336094791952489209369) (28631571051950000000000) := by simp only [q11EdgeS005G024082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28631571051950000000000 ≤ (7336094791952489209369 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G024082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082E0AtanPositive.lo = N3.frac (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5e916b6f339313d
  have hBridge10 : q11EdgeS005G024082E0AtanPositive.hi = N3.frac (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a0ccedb6a5dfcfe6
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (275788175169 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 149728366085800423328510676835024244942132780509867668964353179847854183080138364637942773800045898879038922879848537872302420710625540534941350110227360922477383137254965248 rfl
  have hInt13 : (58705621267464902322397942768875781308160753713278107022509815205758469229545480661354233888584425353017086141787038470620377469681335684345226652017649301247413183702953923 : Int) * 1099511627776 < ((275788175169 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 84319062378773720377432386488149094441357125782211463483702152971019383362795866036211037801256248357249475035272007204856613132405265068371639612413023077522616862745034751 rfl
  have hBridge14 : (rdn q11EdgeS005G024082E0AtanPositive.lo) = N3.frac (275788175169) 1099511627776 := root129_rdn_cert (275788175169 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((275788175171 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 149728366600476161795726948694279385549789401987730876633497355815502050066721062208043501943773108460745463940772310792874171727830190242977646486389071059168357882282377215 rfl
  have hInt17 : (58705621267677767219018146242536620948942121201941149015577726395292893703355804489564834191361240558801372729535317504402145552596823355234419552477387318498999185120890941 : Int) * 1099511627776 ≤ (275788175171 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84319061864097981910216114628893953833700504304348255814557977003371516376213168466110309657529038775542933974348234284284862115200615360335343236251312940831642117717622784 rfl
  have hBridge18 : (rup q11EdgeS005G024082E0AtanPositive.hi) = N3.frac (275788175171) 1099511627776 := root129_rup_cert (275788175171 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G024082E0AtanValue.lo = N3.frac (275788175169) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G024082E0AtanValue.hi = N3.frac (275788175171) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (275788175169 : Int) * 1099511627776 = (275788175169 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G024082E0AtanPositive.lo) = q11EdgeS005G024082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (275788175171 : Int) * 1099511627776 = (275788175171 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G024082E0AtanPositive.hi) = q11EdgeS005G024082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G024082E0 : EV := ⟨⟨((-25088764943 : Rat) / 549755813888), ((-50177529879 : Rat) / 1099511627776)⟩, ⟨((-449771357925 : Rat) / 2199023255552), ((-112442839471 : Rat) / 549755813888)⟩, ⟨((275788175169 : Rat) / 1099511627776), ((275788175171 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G024082E0AtU_exact : edge q11EdgeS005G024082E0U q11EdgeS005G024082Y = q11EdgeS005G024082E0 := by
  refine q11Edge082_exact q11EdgeS005G024082E0U q11EdgeS005G024082Y q11EdgeS005G024082E0LogArgument q11EdgeS005G024082E0AtanArgument q11EdgeS005G024082E0LogValue q11EdgeS005G024082E0AtanValue q11EdgeS005G024082E0
    q11EdgeS005G024082E0LogArgument_exact q11EdgeS005G024082E0AtanArgument_exact q11EdgeS005G024082E0LogValue_exact q11EdgeS005G024082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082E0U = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (36264348921754399405000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 36264348921754399405000 ≤ (7336094791952489209369 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G024082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082E0LogValue.lo = N3.frac (-449771357925) (1099511627776) := by simp only [q11EdgeS005G024082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082E0LogValue.hi = N3.frac (-112442839471) (274877906944) := by simp only [q11EdgeS005G024082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-449771357925 : Int) * (2199023255552 : Int) = (-449771357925 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.lo) = N3.frac (-449771357925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-112442839471 : Int) * (549755813888 : Int) = (-112442839471 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.hi) = N3.frac (-112442839471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082E0AtanValue.lo = N3.frac (275788175169) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082E0AtanValue.hi = N3.frac (275788175171) (1099511627776) := by simp only [q11EdgeS005G024082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-449771357925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2648794613477 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.lo) - (1 : Rat)) = N3.frac (-2648794613477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7336094791952489209369 : Int) * (-2648794613477 : Int) * (79746146626390020294961591746560000 : Int) = (-19431808368880426385478573682066013 : Int) * 36264348921754399405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.lo) - (1 : Rat))) = N3.frac (-19431808368880426385478573682066013) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (275788175169 : Int) * (62301677051867203355438743552 : Int) = (12337888644748212810983671875 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082E0AtanValue.lo) = N3.frac (12337888644748212810983671875) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-19431808368880426385478573682066013 : Int) * 62301677051867203355438743552 + (12337888644748212810983671875 : Int) * 79746146626390020294961591746560000) * (79746146626390020294961591746560000 : Int) = (-3639310903602713987419473682066013 : Int) * 79746146626390020294961591746560000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E0AtanValue.lo)) = N3.frac (-3639310903602713987419473682066013) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-112442839471 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-662198653359 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.hi) - (1 : Rat)) = N3.frac (-662198653359) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (7336094791952489209369 : Int) * (-662198653359 : Int) * (19936536656597505073740397936640000 : Int) = (-4857952092144911624752130406120471 : Int) * 36264348921754399405000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.hi) - (1 : Rat))) = N3.frac (-4857952092144911624752130406120471) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (275788175171 : Int) * (62301677051867203355438743552 : Int) = (12337888644837686470521015625 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082E0AtanValue.hi) = N3.frac (12337888644837686470521015625) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-4857952092144911624752130406120471 : Int) * 62301677051867203355438743552 + (12337888644837686470521015625 : Int) * 19936536656597505073740397936640000) * (19936536656597505073740397936640000 : Int) = (-909827725796851954185405406120471 : Int) * 19936536656597505073740397936640000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E0AtanValue.hi)) = N3.frac (-909827725796851954185405406120471) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (79746146626390020294961591746560000 : Nat) := by decide +kernel
  have hInt79 : (-50177529886 : Int) * 79746146626390020294961591746560000 ≤ (-3639310903602713987419473682066013 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-3639310903602713987419473682066013 : Int) * 1099511627776 < ((-50177529886 : Int)+1) * 79746146626390020294961591746560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E0AtanValue.lo))) = N3.frac (-50177529886) 1099511627776 := root129_rdn_cert (-50177529886 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (19936536656597505073740397936640000 : Nat) := by decide +kernel
  have hInt83 : ((-50177529879 : Int)-1) * 19936536656597505073740397936640000 < (-909827725796851954185405406120471 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-909827725796851954185405406120471 : Int) * 1099511627776 ≤ (-50177529879 : Int) * 19936536656597505073740397936640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E0AtanValue.hi))) = N3.frac (-50177529879) 1099511627776 := root129_rup_cert (-50177529879 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082E0.g.lo = N3.frac (-25088764943) (549755813888) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-50177529886 : Int) * 549755813888 = (-25088764943 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E0AtanValue.lo))) = q11EdgeS005G024082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082E0.g.hi = N3.frac (-50177529879) (1099511627776) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-50177529879 : Int) * 1099511627776 = (-50177529879 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082E0AtanValue.hi))) = q11EdgeS005G024082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082E0.l.lo = N3.frac (-449771357925) (2199023255552) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-449771357925 : Int) * 2199023255552 = (-449771357925 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.lo) = q11EdgeS005G024082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082E0.l.hi = N3.frac (-112442839471) (549755813888) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-112442839471 : Int) * 549755813888 = (-112442839471 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082E0LogValue.hi) = q11EdgeS005G024082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082E0.a.lo = N3.frac (275788175169) (1099511627776) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (275788175169 : Int) * 1099511627776 = (275788175169 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082E0AtanValue.lo = q11EdgeS005G024082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082E0.a.hi = N3.frac (275788175171) (1099511627776) := by simp only [q11EdgeS005G024082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (275788175171 : Int) * 1099511627776 = (275788175171 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082E0AtanValue.hi = q11EdgeS005G024082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082E0_exact : edge (q11EdgeS005G024082X) q11EdgeS005G024082Y = q11EdgeS005G024082E0 := by
  rw [q11EdgeS005G024082E0U_exact]
  exact q11EdgeS005G024082E0AtU_exact

end Li2Lean.P0.Q11Data
end
