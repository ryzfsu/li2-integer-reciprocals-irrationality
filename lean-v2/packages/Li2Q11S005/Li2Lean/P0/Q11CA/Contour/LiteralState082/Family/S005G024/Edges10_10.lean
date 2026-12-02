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

def q11EdgeS005G024082F01U : Rat := ((61732618174584088316869 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082F01LogArgument : Rat := ((4630683007591850925965480259516314861349963161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082F01AtanArgument : Rat := ((61732618174584088316869 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082F01U_exact : q11EdgeS005G024082X + frequencyEdge 1 = q11EdgeS005G024082F01U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 2 + (3 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (61732618174584088316869 : Int) * 36264348921754399405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X + frequencyEdge 1) = N3.frac (61732618174584088316869) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082F01U = N3.frac (61732618174584088316869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (61732618174584088316869 : Int) * 36264348921754399405000 = (61732618174584088316869 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X + frequencyEdge 1) = q11EdgeS005G024082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082F01LogArgument_exact : q11EdgeS005G024082F01U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082F01LogArgument := by
  have hBridge1 : q11EdgeS005G024082F01U = N3.frac (61732618174584088316869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (61732618174584088316869 : Int) * (61732618174584088316869 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (3810916146688989696366677759516314861349963161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F01U * q11EdgeS005G024082F01U) = N3.frac (3810916146688989696366677759516314861349963161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01U ^ 2) = (q11EdgeS005G024082F01U * q11EdgeS005G024082F01U) := pow_two q11EdgeS005G024082F01U
  have hBridge8 : (q11EdgeS005G024082F01U ^ 2) = N3.frac (3810916146688989696366677759516314861349963161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3810916146688989696366677759516314861349963161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (4630683007591850925965480259516314861349963161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082F01U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (4630683007591850925965480259516314861349963161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082F01LogArgument = N3.frac (4630683007591850925965480259516314861349963161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4630683007591850925965480259516314861349963161 : Int) * 1315103002718749470738998702472264354025000000 = (4630683007591850925965480259516314861349963161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082F01U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082F01AtanArgument_exact : q11EdgeS005G024082F01U / q11EdgeS005G024082Y = q11EdgeS005G024082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G024082F01U = N3.frac (61732618174584088316869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (61732618174584088316869 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (61732618174584088316869 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F01U / q11EdgeS005G024082Y) = N3.frac (61732618174584088316869) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082F01AtanArgument = N3.frac (61732618174584088316869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (61732618174584088316869 : Int) * 28631571051950000000000 = (61732618174584088316869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082F01U / q11EdgeS005G024082Y) = q11EdgeS005G024082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082F01LogK : Int := 2
def q11EdgeS005G024082F01LogDown : Rat := ((483944014353 : Rat) / 549755813888)
def q11EdgeS005G024082F01LogUp : Rat := ((967888028707 : Rat) / 1099511627776)
def q11EdgeS005G024082F01LogY : Rat := ((-65811799535 : Rat) / 1033699828241)
theorem q11EdgeS005G024082F01LogK_exact : logRed q11EdgeS005G024082F01LogArgument = q11EdgeS005G024082F01LogK := by
  have hBridge1 : q11EdgeS005G024082F01LogArgument = N3.frac (4630683007591850925965480259516314861349963161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (393756905131790286502651833612967963820486441 : Int) * 4630683007591850925965480259516314861349963161 + (-1386479542626126806339740619085003098301936018 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082F01LogArgument.num = (4630683007591850925965480259516314861349963161 : Int) ∧ q11EdgeS005G024082F01LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (393756905131790286502651833612967963820486441) (-1386479542626126806339740619085003098301936018) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 151 ≤ 4630683007591850925965480259516314861349963161 := by decide +kernel
  have hInt6 : (4630683007591850925965480259516314861349963161 : Nat) < 2 ^ (151 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4630683007591850925965480259516314861349963161 = 151 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4630683007591850925965480259516314861349963161 : Int) * 1 * (5260412010874997882955994809889057416100000000 : Int) = (4630683007591850925965480259516314861349963161 : Int) * 1315103002718749470738998702472264354025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F01LogArgument / pow2z (2 : Int)) = N3.frac (4630683007591850925965480259516314861349963161) (5260412010874997882955994809889057416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4630683007591850925965480259516314861349963161 : Int) * 3 ≤ (4 : Int) * 5260412010874997882955994809889057416100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082F01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (5260412010874997882955994809889057416100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 5260412010874997882955994809889057416100000000 ≤ (4630683007591850925965480259516314861349963161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082F01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (151 : Int) - 149 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082F01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4630683007591850925965480259516314861349963161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082F01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G024082F01LogDown_exact : rdn (q11EdgeS005G024082F01LogArgument / pow2z q11EdgeS005G024082F01LogK) = q11EdgeS005G024082F01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G024082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F01LogArgument = N3.frac (4630683007591850925965480259516314861349963161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5260412010874997882955994809889057416100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4630683007591850925965480259516314861349963161 : Int) * 1 * (5260412010874997882955994809889057416100000000 : Int) = (4630683007591850925965480259516314861349963161 : Int) * 1315103002718749470738998702472264354025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F01LogArgument / pow2z q11EdgeS005G024082F01LogK) = N3.frac (4630683007591850925965480259516314861349963161) (5260412010874997882955994809889057416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5260412010874997882955994809889057416100000000 : Nat) := by decide +kernel
  have hInt17 : (967888028706 : Int) * 5260412010874997882955994809889057416100000000 ≤ (4630683007591850925965480259516314861349963161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4630683007591850925965480259516314861349963161 : Int) * 1099511627776 < ((967888028706 : Int)+1) * 5260412010874997882955994809889057416100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082F01LogArgument / pow2z q11EdgeS005G024082F01LogK)) = N3.frac (967888028706) 1099511627776 := root129_rdn_cert (967888028706 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082F01LogDown = N3.frac (483944014353) (549755813888) := by simp only [q11EdgeS005G024082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (967888028706 : Int) * 549755813888 = (483944014353 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082F01LogArgument / pow2z q11EdgeS005G024082F01LogK)) = q11EdgeS005G024082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082F01LogUp_exact : rup (q11EdgeS005G024082F01LogArgument / pow2z q11EdgeS005G024082F01LogK) = q11EdgeS005G024082F01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082F01LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G024082F01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F01LogArgument = N3.frac (4630683007591850925965480259516314861349963161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5260412010874997882955994809889057416100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4630683007591850925965480259516314861349963161 : Int) * 1 * (5260412010874997882955994809889057416100000000 : Int) = (4630683007591850925965480259516314861349963161 : Int) * 1315103002718749470738998702472264354025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F01LogArgument / pow2z q11EdgeS005G024082F01LogK) = N3.frac (4630683007591850925965480259516314861349963161) (5260412010874997882955994809889057416100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (5260412010874997882955994809889057416100000000 : Nat) := by decide +kernel
  have hInt17 : ((967888028707 : Int)-1) * 5260412010874997882955994809889057416100000000 < (4630683007591850925965480259516314861349963161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4630683007591850925965480259516314861349963161 : Int) * 1099511627776 ≤ (967888028707 : Int) * 5260412010874997882955994809889057416100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082F01LogArgument / pow2z q11EdgeS005G024082F01LogK)) = N3.frac (967888028707) 1099511627776 := root129_rup_cert (967888028707 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082F01LogUp = N3.frac (967888028707) (1099511627776) := by simp only [q11EdgeS005G024082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (967888028707 : Int) * 1099511627776 = (967888028707 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082F01LogArgument / pow2z q11EdgeS005G024082F01LogK)) = q11EdgeS005G024082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082F01LogY_exact : logCoordinate q11EdgeS005G024082F01LogDown = q11EdgeS005G024082F01LogY := by
  have hBridge1 : q11EdgeS005G024082F01LogDown = N3.frac (483944014353) (549755813888) := by simp only [q11EdgeS005G024082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((483944014353 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-65811799535 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082F01LogDown - (1 : Rat)) = N3.frac (-65811799535) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((483944014353 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1033699828241 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082F01LogDown + (1 : Rat)) = N3.frac (1033699828241) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-65811799535 : Int) * 549755813888 * (1033699828241 : Int) = (-65811799535 : Int) * 549755813888 * (1033699828241 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082F01LogDown - (1 : Rat)) / (q11EdgeS005G024082F01LogDown + (1 : Rat))) = N3.frac (-65811799535) (1033699828241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082F01LogDown = ((q11EdgeS005G024082F01LogDown - (1 : Rat)) / (q11EdgeS005G024082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082F01LogDown = N3.frac (-65811799535) (1033699828241) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-65811799535 : Int) * 1033699828241 = (-65811799535 : Int) * 1033699828241 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082F01LogDown = q11EdgeS005G024082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082F01LogH0 : Rat := ((966641636250840156601025334338462392689181572093566895364214947138211576928965094206853957502374271718671441799500708975868 : Rat) / 965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893)
def q11EdgeS005G024082F01LogH1 : Rat := ((301873875491680765146297138006408635073912047701202351160989358151989907545597884433164542071767111 : Rat) / 903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653)
def q11EdgeS005G024082F01LogH2 : Rat := ((847928929182023795390682652594804482703089856553201136456880205942091803488 : Rat) / 4227366520690539526649622520808745207480355577450859377981025434955402073065)
def q11EdgeS005G024082F01LogH3 : Rat := ((113392548783139737506852395822255926139349478936239 : Rat) / 791245059025494936239775802626103825811200147510773)
def q11EdgeS005G024082F01LogH4 : Rat := ((11792869420582517148640916 : Rat) / 105784998155641817214254019)
def q11EdgeS005G024082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082F01LogP1 : Rat := ((4331192958035026216225 : Rat) / 1068535334905472901154081)
def q11EdgeS005G024082F01LogP2 : Rat := ((18759232439732200366119437522923040453250625 : Rat) / 1141767761941551134545131028320496141141702954561)
def q11EdgeS005G024082F01LogP3 : Rat := ((81249855441110330563230623917323959969921516018048728395366390625 : Rat) / 1220019197890487597878678938184342051220881840534158550643874584402713441)
def q11EdgeS005G024082F01LogP4 : Rat := ((351908801727900922441446975233048851494267807535336568843193526668239619236129062890625 : Rat) / 1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721)
def q11EdgeS005G024082F01LogP5 : Rat := ((1524184923914428741180901417784592671118345494201575221708311391925115935676725601114490450107563654775390625 : Rat) / 1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401)
def q11EdgeS005G024082F01LogP6 : Rat := ((6601539009201325989107436779286800552945920192469033914614485888228397832629814717816604171868759287586080045779332835840087890625 : Rat) / 1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481)
theorem q11EdgeS005G024082F01LogH6_exact : hsum (q11EdgeS005G024082F01LogY ^ 2) 6 0 = q11EdgeS005G024082F01LogH6 := by
  have hBridge1 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge8 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082F01LogH5_exact : hsum (q11EdgeS005G024082F01LogY ^ 2) 5 1 = q11EdgeS005G024082F01LogH5 := by
  have hBridge1 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge8 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4331192958035026216225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1068535334905472901154081 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH6)) = q11EdgeS005G024082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 5 0 q11EdgeS005G024082F01LogH6 q11EdgeS005G024082F01LogH5 q11EdgeS005G024082F01LogH6_exact hBridge32
theorem q11EdgeS005G024082F01LogH4_exact : hsum (q11EdgeS005G024082F01LogY ^ 2) 4 2 = q11EdgeS005G024082F01LogH4 := by
  have hBridge1 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge8 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F01LogH4 = N3.frac (11792869420582517148640916) (105784998155641817214254019) := by simp only [q11EdgeS005G024082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11753888683960201912694891 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4331192958035026216225 : Int) * (1 : Int) * (11753888683960201912694891 : Int) = (4331192958035026216225 : Int) * 1068535334905472901154081 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH5) = N3.frac (4331192958035026216225) (11753888683960201912694891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11753888683960201912694891 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (105784998155641817214254019 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11753888683960201912694891 + (4331192958035026216225 : Int) * 9) * (105784998155641817214254019 : Int) = (11792869420582517148640916 : Int) * 9 * 11753888683960201912694891 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH5)) = N3.frac (11792869420582517148640916) (105784998155641817214254019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105784998155641817214254019 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (105784998155641817214254019 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11792869420582517148640916 : Int) * 105784998155641817214254019 = (11792869420582517148640916 : Int) * 105784998155641817214254019 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH5)) = q11EdgeS005G024082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 4 1 q11EdgeS005G024082F01LogH5 q11EdgeS005G024082F01LogH4 q11EdgeS005G024082F01LogH5_exact hBridge32
theorem q11EdgeS005G024082F01LogH3_exact : hsum (q11EdgeS005G024082F01LogY ^ 2) 3 3 = q11EdgeS005G024082F01LogH3 := by
  have hBridge1 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge8 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F01LogH3 = N3.frac (113392548783139737506852395822255926139349478936239) (791245059025494936239775802626103825811200147510773) := by simp only [q11EdgeS005G024082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F01LogH4 = N3.frac (11792869420582517148640916) (105784998155641817214254019) := by simp only [q11EdgeS005G024082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (105784998155641817214254019 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (113035008432213562319967971803729117973028592501539 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4331192958035026216225 : Int) * (11792869420582517148640916 : Int) * (113035008432213562319967971803729117973028592501539 : Int) = (51077192989453598126346288360972595188698062100 : Int) * 1068535334905472901154081 * 105784998155641817214254019 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH4) = N3.frac (51077192989453598126346288360972595188698062100) (113035008432213562319967971803729117973028592501539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (113035008432213562319967971803729117973028592501539 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (791245059025494936239775802626103825811200147510773 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 113035008432213562319967971803729117973028592501539 + (51077192989453598126346288360972595188698062100 : Int) * 7) * (791245059025494936239775802626103825811200147510773 : Int) = (113392548783139737506852395822255926139349478936239 : Int) * 7 * 113035008432213562319967971803729117973028592501539 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH4)) = N3.frac (113392548783139737506852395822255926139349478936239) (791245059025494936239775802626103825811200147510773) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (791245059025494936239775802626103825811200147510773 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (791245059025494936239775802626103825811200147510773 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (113392548783139737506852395822255926139349478936239 : Int) * 791245059025494936239775802626103825811200147510773 = (113392548783139737506852395822255926139349478936239 : Int) * 791245059025494936239775802626103825811200147510773 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH4)) = q11EdgeS005G024082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 3 2 q11EdgeS005G024082F01LogH4 q11EdgeS005G024082F01LogH3 q11EdgeS005G024082F01LogH4_exact hBridge32
theorem q11EdgeS005G024082F01LogH2_exact : hsum (q11EdgeS005G024082F01LogY ^ 2) 2 4 = q11EdgeS005G024082F01LogH2 := by
  have hBridge1 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge8 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F01LogH2 = N3.frac (847928929182023795390682652594804482703089856553201136456880205942091803488) (4227366520690539526649622520808745207480355577450859377981025434955402073065) := by simp only [q11EdgeS005G024082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F01LogH3 = N3.frac (113392548783139737506852395822255926139349478936239) (791245059025494936239775802626103825811200147510773) := by simp only [q11EdgeS005G024082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (791245059025494936239775802626103825811200147510773 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (845473304138107905329924504161749041496071115490171875596205086991080414613 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4331192958035026216225 : Int) * (113392548783139737506852395822255926139349478936239 : Int) * (845473304138107905329924504161749041496071115490171875596205086991080414613 : Int) = (491125008783178012151629686611088241403748212605852172135023790202277775 : Int) * 1068535334905472901154081 * 791245059025494936239775802626103825811200147510773 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH3) = N3.frac (491125008783178012151629686611088241403748212605852172135023790202277775) (845473304138107905329924504161749041496071115490171875596205086991080414613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (845473304138107905329924504161749041496071115490171875596205086991080414613 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4227366520690539526649622520808745207480355577450859377981025434955402073065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 845473304138107905329924504161749041496071115490171875596205086991080414613 + (491125008783178012151629686611088241403748212605852172135023790202277775 : Int) * 5) * (4227366520690539526649622520808745207480355577450859377981025434955402073065 : Int) = (847928929182023795390682652594804482703089856553201136456880205942091803488 : Int) * 5 * 845473304138107905329924504161749041496071115490171875596205086991080414613 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH3)) = N3.frac (847928929182023795390682652594804482703089856553201136456880205942091803488) (4227366520690539526649622520808745207480355577450859377981025434955402073065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4227366520690539526649622520808745207480355577450859377981025434955402073065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4227366520690539526649622520808745207480355577450859377981025434955402073065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (847928929182023795390682652594804482703089856553201136456880205942091803488 : Int) * 4227366520690539526649622520808745207480355577450859377981025434955402073065 = (847928929182023795390682652594804482703089856553201136456880205942091803488 : Int) * 4227366520690539526649622520808745207480355577450859377981025434955402073065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH3)) = q11EdgeS005G024082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 2 3 q11EdgeS005G024082F01LogH3 q11EdgeS005G024082F01LogH2 q11EdgeS005G024082F01LogH3_exact hBridge32
theorem q11EdgeS005G024082F01LogH1_exact : hsum (q11EdgeS005G024082F01LogY ^ 2) 1 5 = q11EdgeS005G024082F01LogH1 := by
  have hBridge1 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge8 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F01LogH1 = N3.frac (301873875491680765146297138006408635073912047701202351160989358151989907545597884433164542071767111) (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653) := by simp only [q11EdgeS005G024082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F01LogH2 = N3.frac (847928929182023795390682652594804482703089856553201136456880205942091803488) (4227366520690539526649622520808745207480355577450859377981025434955402073065) := by simp only [q11EdgeS005G024082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4227366520690539526649622520808745207480355577450859377981025434955402073065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4331192958035026216225 : Int) * (847928929182023795390682652594804482703089856553201136456880205942091803488 : Int) * (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 : Int) = (734508761397472380960303968314365362362119554133442522474174654969486438307799134968354179438560 : Int) * 1068535334905472901154081 * 4227366520690539526649622520808745207480355577450859377981025434955402073065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH2) = N3.frac (734508761397472380960303968314365362362119554133442522474174654969486438307799134968354179438560) (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 + (734508761397472380960303968314365362362119554133442522474174654969486438307799134968354179438560 : Int) * 3) * (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 : Int) = (301873875491680765146297138006408635073912047701202351160989358151989907545597884433164542071767111 : Int) * 3 * 903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH2)) = N3.frac (301873875491680765146297138006408635073912047701202351160989358151989907545597884433164542071767111) (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (301873875491680765146297138006408635073912047701202351160989358151989907545597884433164542071767111 : Int) * 903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 = (301873875491680765146297138006408635073912047701202351160989358151989907545597884433164542071767111 : Int) * 903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH2)) = q11EdgeS005G024082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 1 4 q11EdgeS005G024082F01LogH2 q11EdgeS005G024082F01LogH1 q11EdgeS005G024082F01LogH2_exact hBridge32
theorem q11EdgeS005G024082F01LogH0_exact : hsum (q11EdgeS005G024082F01LogY ^ 2) 0 6 = q11EdgeS005G024082F01LogH0 := by
  have hBridge1 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge8 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F01LogH0 = N3.frac (966641636250840156601025334338462392689181572093566895364214947138211576928965094206853957502374271718671441799500708975868) (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893) := by simp only [q11EdgeS005G024082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F01LogH1 = N3.frac (301873875491680765146297138006408635073912047701202351160989358151989907545597884433164542071767111) (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653) := by simp only [q11EdgeS005G024082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (4331192958035026216225 : Int) * (301873875491680765146297138006408635073912047701202351160989358151989907545597884433164542071767111 : Int) * (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 : Int) = (1307474003744310017221344342577598886416430804802613673720935060085081774292120185872329956823591024590813162297729575975 : Int) * 1068535334905472901154081 * 903418100190849878296010502114282809134649784441206725915545550491061263321870255894588563676985653 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH1) = N3.frac (1307474003744310017221344342577598886416430804802613673720935060085081774292120185872329956823591024590813162297729575975) (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 + (1307474003744310017221344342577598886416430804802613673720935060085081774292120185872329956823591024590813162297729575975 : Int) * 1) * (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 : Int) = (966641636250840156601025334338462392689181572093566895364214947138211576928965094206853957502374271718671441799500708975868 : Int) * 1 * 965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH1)) = N3.frac (966641636250840156601025334338462392689181572093566895364214947138211576928965094206853957502374271718671441799500708975868) (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (966641636250840156601025334338462392689181572093566895364214947138211576928965094206853957502374271718671441799500708975868 : Int) * 965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 = (966641636250840156601025334338462392689181572093566895364214947138211576928965094206853957502374271718671441799500708975868 : Int) * 965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082F01LogY ^ 2) * q11EdgeS005G024082F01LogH1)) = q11EdgeS005G024082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 0 5 q11EdgeS005G024082F01LogH1 q11EdgeS005G024082F01LogH0 q11EdgeS005G024082F01LogH1_exact hBridge32
theorem q11EdgeS005G024082F01LogP0_exact : (q11EdgeS005G024082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082F01LogP0 := by
  have hBridge1 : q11EdgeS005G024082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082F01LogP1_exact : (q11EdgeS005G024082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082F01LogP1 := by
  have hBridge1 : q11EdgeS005G024082F01LogP1 = N3.frac (4331192958035026216225) (1068535334905472901154081) := by simp only [q11EdgeS005G024082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge10 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (4331192958035026216225 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1 * 1068535334905472901154081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F01LogP0 * (q11EdgeS005G024082F01LogY ^ 2)) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4331192958035026216225 : Int) * 1068535334905472901154081 = (4331192958035026216225 : Int) * 1068535334905472901154081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F01LogP0 * (q11EdgeS005G024082F01LogY ^ 2)) = q11EdgeS005G024082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 0 q11EdgeS005G024082F01LogP0 q11EdgeS005G024082F01LogP1 q11EdgeS005G024082F01LogP0_exact hBridge19
theorem q11EdgeS005G024082F01LogP2_exact : (q11EdgeS005G024082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082F01LogP2 := by
  have hBridge1 : q11EdgeS005G024082F01LogP2 = N3.frac (18759232439732200366119437522923040453250625) (1141767761941551134545131028320496141141702954561) := by simp only [q11EdgeS005G024082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F01LogP1 = N3.frac (4331192958035026216225) (1068535334905472901154081) := by simp only [q11EdgeS005G024082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge10 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge9.trans hBridge8
  have hInt11 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1141767761941551134545131028320496141141702954561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4331192958035026216225 : Int) * (4331192958035026216225 : Int) * (1141767761941551134545131028320496141141702954561 : Int) = (18759232439732200366119437522923040453250625 : Int) * 1068535334905472901154081 * 1068535334905472901154081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F01LogP1 * (q11EdgeS005G024082F01LogY ^ 2)) = N3.frac (18759232439732200366119437522923040453250625) (1141767761941551134545131028320496141141702954561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1141767761941551134545131028320496141141702954561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1141767761941551134545131028320496141141702954561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18759232439732200366119437522923040453250625 : Int) * 1141767761941551134545131028320496141141702954561 = (18759232439732200366119437522923040453250625 : Int) * 1141767761941551134545131028320496141141702954561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F01LogP1 * (q11EdgeS005G024082F01LogY ^ 2)) = q11EdgeS005G024082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 1 q11EdgeS005G024082F01LogP1 q11EdgeS005G024082F01LogP2 q11EdgeS005G024082F01LogP1_exact hBridge19
theorem q11EdgeS005G024082F01LogP3_exact : (q11EdgeS005G024082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082F01LogP3 := by
  have hBridge1 : q11EdgeS005G024082F01LogP3 = N3.frac (81249855441110330563230623917323959969921516018048728395366390625) (1220019197890487597878678938184342051220881840534158550643874584402713441) := by simp only [q11EdgeS005G024082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F01LogP2 = N3.frac (18759232439732200366119437522923040453250625) (1141767761941551134545131028320496141141702954561) := by simp only [q11EdgeS005G024082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge10 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge9.trans hBridge8
  have hInt11 : (1141767761941551134545131028320496141141702954561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1220019197890487597878678938184342051220881840534158550643874584402713441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18759232439732200366119437522923040453250625 : Int) * (4331192958035026216225 : Int) * (1220019197890487597878678938184342051220881840534158550643874584402713441 : Int) = (81249855441110330563230623917323959969921516018048728395366390625 : Int) * 1141767761941551134545131028320496141141702954561 * 1068535334905472901154081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F01LogP2 * (q11EdgeS005G024082F01LogY ^ 2)) = N3.frac (81249855441110330563230623917323959969921516018048728395366390625) (1220019197890487597878678938184342051220881840534158550643874584402713441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1220019197890487597878678938184342051220881840534158550643874584402713441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1220019197890487597878678938184342051220881840534158550643874584402713441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81249855441110330563230623917323959969921516018048728395366390625 : Int) * 1220019197890487597878678938184342051220881840534158550643874584402713441 = (81249855441110330563230623917323959969921516018048728395366390625 : Int) * 1220019197890487597878678938184342051220881840534158550643874584402713441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F01LogP2 * (q11EdgeS005G024082F01LogY ^ 2)) = q11EdgeS005G024082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 2 q11EdgeS005G024082F01LogP2 q11EdgeS005G024082F01LogP3 q11EdgeS005G024082F01LogP2_exact hBridge19
theorem q11EdgeS005G024082F01LogP4_exact : (q11EdgeS005G024082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082F01LogP4 := by
  have hBridge1 : q11EdgeS005G024082F01LogP4 = N3.frac (351908801727900922441446975233048851494267807535336568843193526668239619236129062890625) (1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721) := by simp only [q11EdgeS005G024082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F01LogP3 = N3.frac (81249855441110330563230623917323959969921516018048728395366390625) (1220019197890487597878678938184342051220881840534158550643874584402713441) := by simp only [q11EdgeS005G024082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge10 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge9.trans hBridge8
  have hInt11 : (1220019197890487597878678938184342051220881840534158550643874584402713441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (81249855441110330563230623917323959969921516018048728395366390625 : Int) * (4331192958035026216225 : Int) * (1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721 : Int) = (351908801727900922441446975233048851494267807535336568843193526668239619236129062890625 : Int) * 1220019197890487597878678938184342051220881840534158550643874584402713441 * 1068535334905472901154081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F01LogP3 * (q11EdgeS005G024082F01LogY ^ 2)) = N3.frac (351908801727900922441446975233048851494267807535336568843193526668239619236129062890625) (1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (351908801727900922441446975233048851494267807535336568843193526668239619236129062890625 : Int) * 1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721 = (351908801727900922441446975233048851494267807535336568843193526668239619236129062890625 : Int) * 1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F01LogP3 * (q11EdgeS005G024082F01LogY ^ 2)) = q11EdgeS005G024082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 3 q11EdgeS005G024082F01LogP3 q11EdgeS005G024082F01LogP4 q11EdgeS005G024082F01LogP3_exact hBridge19
theorem q11EdgeS005G024082F01LogP5_exact : (q11EdgeS005G024082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082F01LogP5 := by
  have hBridge1 : q11EdgeS005G024082F01LogP5 = N3.frac (1524184923914428741180901417784592671118345494201575221708311391925115935676725601114490450107563654775390625) (1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401) := by simp only [q11EdgeS005G024082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F01LogP4 = N3.frac (351908801727900922441446975233048851494267807535336568843193526668239619236129062890625) (1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721) := by simp only [q11EdgeS005G024082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge10 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge9.trans hBridge8
  have hInt11 : (1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (351908801727900922441446975233048851494267807535336568843193526668239619236129062890625 : Int) * (4331192958035026216225 : Int) * (1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401 : Int) = (1524184923914428741180901417784592671118345494201575221708311391925115935676725601114490450107563654775390625 : Int) * 1303633622209018583399726554277464371045670684619345924842057071415672818646277425533316830702721 * 1068535334905472901154081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F01LogP4 * (q11EdgeS005G024082F01LogY ^ 2)) = N3.frac (1524184923914428741180901417784592671118345494201575221708311391925115935676725601114490450107563654775390625) (1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1524184923914428741180901417784592671118345494201575221708311391925115935676725601114490450107563654775390625 : Int) * 1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401 = (1524184923914428741180901417784592671118345494201575221708311391925115935676725601114490450107563654775390625 : Int) * 1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F01LogP4 * (q11EdgeS005G024082F01LogY ^ 2)) = q11EdgeS005G024082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 4 q11EdgeS005G024082F01LogP4 q11EdgeS005G024082F01LogP5 q11EdgeS005G024082F01LogP4_exact hBridge19
theorem q11EdgeS005G024082F01LogP6_exact : (q11EdgeS005G024082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082F01LogP6 := by
  have hBridge1 : q11EdgeS005G024082F01LogP6 = N3.frac (6601539009201325989107436779286800552945920192469033914614485888228397832629814717816604171868759287586080045779332835840087890625) (1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481) := by simp only [q11EdgeS005G024082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F01LogP5 = N3.frac (1524184923914428741180901417784592671118345494201575221708311391925115935676725601114490450107563654775390625) (1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401) := by simp only [q11EdgeS005G024082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge10 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge9.trans hBridge8
  have hInt11 : (1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1524184923914428741180901417784592671118345494201575221708311391925115935676725601114490450107563654775390625 : Int) * (4331192958035026216225 : Int) * (1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481 : Int) = (6601539009201325989107436779286800552945920192469033914614485888228397832629814717816604171868759287586080045779332835840087890625 : Int) * 1392978589101148407768836926400988158445548544428231286710669570098306630814823916336192824741054373295931643055126954401 * 1068535334905472901154081 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F01LogP5 * (q11EdgeS005G024082F01LogY ^ 2)) = N3.frac (6601539009201325989107436779286800552945920192469033914614485888228397832629814717816604171868759287586080045779332835840087890625) (1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6601539009201325989107436779286800552945920192469033914614485888228397832629814717816604171868759287586080045779332835840087890625 : Int) * 1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481 = (6601539009201325989107436779286800552945920192469033914614485888228397832629814717816604171868759287586080045779332835840087890625 : Int) * 1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F01LogP5 * (q11EdgeS005G024082F01LogY ^ 2)) = q11EdgeS005G024082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01LogY ^ 2) 5 q11EdgeS005G024082F01LogP5 q11EdgeS005G024082F01LogP6 q11EdgeS005G024082F01LogP5_exact hBridge19
def q11EdgeS005G024082F01LogPositive : QI := ⟨((692026782001 : Rat) / 549755813888), ((346013391001 : Rat) / 274877906944)⟩
theorem q11EdgeS005G024082F01LogPositive_exact : logPos q11EdgeS005G024082F01LogArgument q11EdgeS005G024082F01LogK = q11EdgeS005G024082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082F01LogArgument q11EdgeS005G024082F01LogK q11EdgeS005G024082F01LogDown q11EdgeS005G024082F01LogUp q11EdgeS005G024082F01LogY q11EdgeS005G024082F01LogH0 q11EdgeS005G024082F01LogP6 q11EdgeS005G024082F01LogPositive
    q11EdgeS005G024082F01LogDown_exact q11EdgeS005G024082F01LogUp_exact q11EdgeS005G024082F01LogY_exact q11EdgeS005G024082F01LogH0_exact q11EdgeS005G024082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F01LogDown = N3.frac (483944014353) (549755813888) := by simp only [q11EdgeS005G024082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082F01LogUp = N3.frac (967888028707) (1099511627776) := by simp only [q11EdgeS005G024082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082F01LogY = N3.frac (-65811799535) (1033699828241) := by simp only [q11EdgeS005G024082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082F01LogH0 = N3.frac (966641636250840156601025334338462392689181572093566895364214947138211576928965094206853957502374271718671441799500708975868) (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893) := by simp only [q11EdgeS005G024082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082F01LogP6 = N3.frac (6601539009201325989107436779286800552945920192469033914614485888228397832629814717816604171868759287586080045779332835840087890625) (1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481) := by simp only [q11EdgeS005G024082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (483944014353 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1033699828241 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-65811799535 : Int) * 1 < (0 : Int) * 1033699828241 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G024082F01LogY) = N3.frac (65811799535) (1033699828241) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-65811799535) (1033699828241))
  have hInt18 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-65811799535 : Int) * (966641636250840156601025334338462392689181572093566895364214947138211576928965094206853957502374271718671441799500708975868 : Int) * (997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213 : Int) = (-63616425587124681361554686278939238827796867185837974780822034913710602239265281714953862474167664856890824844238160322210199968621380 : Int) * 1033699828241 * 965334162247095846583803989995884793802765141288764281690494012078126495154672974020981627545550680694080628637202979399893 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0) = N3.frac (-63616425587124681361554686278939238827796867185837974780822034913710602239265281714953862474167664856890824844238160322210199968621380) (997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-63616425587124681361554686278939238827796867185837974780822034913710602239265281714953862474167664856890824844238160322210199968621380 : Int) * (997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213 : Int) = (-127232851174249362723109372557878477655593734371675949561644069827421204478530563429907724948335329713781649688476320644420399937242760 : Int) * 1 * 997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0)) = N3.frac (-127232851174249362723109372557878477655593734371675949561644069827421204478530563429907724948335329713781649688476320644420399937242760) (997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1538607246183766845612664944721758717463373182947186507845699605628696068014830229653810491940270000320707494305809453396198697515551660714042100593753843921 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (65811799535 : Int) * (6601539009201325989107436779286800552945920192469033914614485888228397832629814717816604171868759287586080045779332835840087890625 : Int) * (1538607246183766845612664944721758717463373182947186507845699605628696068014830229653810491940270000320707494305809453396198697515551660714042100593753843921 : Int) = (434459161896040186451324222896108958262004053402880676683724852083173734455261848073138946653471472563784514029293075438350927574593505859375 : Int) * 1033699828241 * 1488446843221348737997777725144687056776315534284963104475841605199549516769135803815233645584778690448593002869009415859908054752345203562060481 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) = N3.frac (434459161896040186451324222896108958262004053402880676683724852083173734455261848073138946653471472563784514029293075438350927574593505859375) (1538607246183766845612664944721758717463373182947186507845699605628696068014830229653810491940270000320707494305809453396198697515551660714042100593753843921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1033699828241 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-65811799535 : Int) * (-65811799535 : Int) * (1068535334905472901154081 : Int) = (4331192958035026216225 : Int) * 1033699828241 * 1033699828241 := by decide +kernel
  have hBridge37 : (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) = N3.frac (4331192958035026216225) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G024082F01LogY ^ 2) = (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogY) := pow_two q11EdgeS005G024082F01LogY
  have hBridge39 : (q11EdgeS005G024082F01LogY ^ 2) = N3.frac (4331192958035026216225) (1068535334905472901154081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1068535334905472901154081 - (4331192958035026216225 : Int) * 1) * (1068535334905472901154081 : Int) = (1064204141947437874937856 : Int) * 1 * 1068535334905472901154081 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2)) = N3.frac (1064204141947437874937856) (1068535334905472901154081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1538607246183766845612664944721758717463373182947186507845699605628696068014830229653810491940270000320707494305809453396198697515551660714042100593753843921 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1068535334905472901154081 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1532370667334044182364369338256406835843979194829711756068487488513282266359113374671563752645822890632577796837024061425333089723805279011367995415457693696 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1064204141947437874937856 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (434459161896040186451324222896108958262004053402880676683724852083173734455261848073138946653471472563784514029293075438350927574593505859375 : Int) * 1068535334905472901154081 * (1532370667334044182364369338256406835843979194829711756068487488513282266359113374671563752645822890632577796837024061425333089723805279011367995415457693696 : Int) = (434459161896040186451324222896108958262004053402880676683724852083173734455261848073138946653471472563784514029293075438350927574593505859375 : Int) * 1538607246183766845612664944721758717463373182947186507845699605628696068014830229653810491940270000320707494305809453396198697515551660714042100593753843921 * (1064204141947437874937856 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2))) = N3.frac (434459161896040186451324222896108958262004053402880676683724852083173734455261848073138946653471472563784514029293075438350927574593505859375) (1532370667334044182364369338256406835843979194829711756068487488513282266359113374671563752645822890632577796837024061425333089723805279011367995415457693696) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1532370667334044182364369338256406835843979194829711756068487488513282266359113374671563752645822890632577796837024061425333089723805279011367995415457693696 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (766185333667022091182184669128203417921989597414855878034243744256641133179556687335781876322911445316288898418512030712666544861902639505683997707728846848 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (434459161896040186451324222896108958262004053402880676683724852083173734455261848073138946653471472563784514029293075438350927574593505859375 : Int) * (766185333667022091182184669128203417921989597414855878034243744256641133179556687335781876322911445316288898418512030712666544861902639505683997707728846848 : Int) = (434459161896040186451324222896108958262004053402880676683724852083173734455261848073138946653471472563784514029293075438350927574593505859375 : Int) * 1 * 1532370667334044182364369338256406835843979194829711756068487488513282266359113374671563752645822890632577796837024061425333089723805279011367995415457693696 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2)))) = N3.frac (434459161896040186451324222896108958262004053402880676683724852083173734455261848073138946653471472563784514029293075438350927574593505859375) (766185333667022091182184669128203417921989597414855878034243744256641133179556687335781876322911445316288898418512030712666544861902639505683997707728846848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS005G024082F01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G024082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G024082F01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G024082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((967888028707 : Int) * 549755813888 - (483944014353 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G024082F01LogUp - q11EdgeS005G024082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (967888028706 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (483944014353 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (967888028706 : Int) = (1 : Int) * 1099511627776 * (483944014353 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082F01LogUp - q11EdgeS005G024082F01LogDown) / q11EdgeS005G024082F01LogDown) = N3.frac (1) (967888028706) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (766185333667022091182184669128203417921989597414855878034243744256641133179556687335781876322911445316288898418512030712666544861902639505683997707728846848 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-127232851174249362723109372557878477655593734371675949561644069827421204478530563429907724948335329713781649688476320644420399937242760 : Int) * 766185333667022091182184669128203417921989597414855878034243744256641133179556687335781876322911445316288898418512030712666544861902639505683997707728846848 - (434459161896040186451324222896108958262004053402880676683724852083173734455261848073138946653471472563784514029293075438350927574593505859375 : Int) * 997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213) * (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 : Int) = (-22566954535236451445959621869803144093831091411503606535368779180591748935664952016948522656383263557655660332001521246780598856536677453619888491072351169385 : Int) * 997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213 * 766185333667022091182184669128203417921989597414855878034243744256641133179556687335781876322911445316288898418512030712666544861902639505683997707728846848 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2))))) = N3.frac (-22566954535236451445959621869803144093831091411503606535368779180591748935664952016948522656383263557655660332001521246780598856536677453619888491072351169385) (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G024082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-22566954535236451445959621869803144093831091411503606535368779180591748935664952016948522656383263557655660332001521246780598856536677453619888491072351169385 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888) * (84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000 : Int) = (106235331358208877358928381831520812102431993348508397066160998977638724392896011155134155093766975885875415671159199635767360834092160163676741843645411015755439029949027971 : Int) * 176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 * 500000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2))))) + ((q11EdgeS005G024082F01LogK : Rat) * L2.lo)) = N3.frac (106235331358208877358928381831520812102431993348508397066160998977638724392896011155134155093766975885875415671159199635767360834092160163676741843645411015755439029949027971) (84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (766185333667022091182184669128203417921989597414855878034243744256641133179556687335781876322911445316288898418512030712666544861902639505683997707728846848 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-127232851174249362723109372557878477655593734371675949561644069827421204478530563429907724948335329713781649688476320644420399937242760 : Int) * 766185333667022091182184669128203417921989597414855878034243744256641133179556687335781876322911445316288898418512030712666544861902639505683997707728846848 + (434459161896040186451324222896108958262004053402880676683724852083173734455261848073138946653471472563784514029293075438350927574593505859375 : Int) * 997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213) * (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 : Int) = (-22566954535236250725826825899237003582040113409164889489496107049719121054783289590683204325409453767462306428181196778335117323135824935491349028872644138135 : Int) * 997865757709992603214742671071156593650742027781057735366599401407598337514456771974013363524052373037231780487682025708322855353778213 * 766185333667022091182184669128203417921989597414855878034243744256641133179556687335781876322911445316288898418512030712666544861902639505683997707728846848 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2))))) = N3.frac (-22566954535236250725826825899237003582040113409164889489496107049719121054783289590683204325409453767462306428181196778335117323135824935491349028872644138135) (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (967888028706 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-22566954535236250725826825899237003582040113409164889489496107049719121054783289590683204325409453767462306428181196778335117323135824935491349028872644138135 : Int) * 967888028706 + (1 : Int) * 176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888) * (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 : Int) = (-22566954535053389891899884967686743347915044487196902363930139415727126729459393645060652356861864785778988486780189730332282326601882411811186215651425064087 : Int) * 176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 * 967888028706 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2))))) + ((q11EdgeS005G024082F01LogUp - q11EdgeS005G024082F01LogDown) / q11EdgeS005G024082F01LogDown)) = N3.frac (-22566954535053389891899884967686743347915044487196902363930139415727126729459393645060652356861864785778988486780189730332282326601882411811186215651425064087) (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G024082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-22566954535053389891899884967686743347915044487196902363930139415727126729459393645060652356861864785778988486780189730332282326601882411811186215651425064087 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888) * (84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000 : Int) = (106235331358296167910311264200691270396366918542983539616876731055652280692991273197053118765952088820667840384333312243811242250891775832926254620567219794875705947626416509 : Int) * 176988812077082103063084658568614989539979597002831707825910304923284101764477594774565613430592543868062735534676279094625971863099509725813003470485363621888 * 250000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2))))) + ((q11EdgeS005G024082F01LogUp - q11EdgeS005G024082F01LogDown) / q11EdgeS005G024082F01LogDown)) + ((q11EdgeS005G024082F01LogK : Rat) * L2.hi)) = N3.frac (106235331358296167910311264200691270396366918542983539616876731055652280692991273197053118765952088820667840384333312243811242250891775832926254620567219794875705947626416509) (84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (1384053564002 : Int) * 84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000 ≤ (106235331358208877358928381831520812102431993348508397066160998977638724392896011155134155093766975885875415671159199635767360834092160163676741843645411015755439029949027971 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (106235331358208877358928381831520812102431993348508397066160998977638724392896011155134155093766975885875415671159199635767360834092160163676741843645411015755439029949027971 : Int) * 1099511627776 < ((1384053564002 : Int)+1) * 84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2))))) + ((q11EdgeS005G024082F01LogK : Rat) * L2.lo))) = N3.frac (1384053564002) 1099511627776 := root129_rdn_cert (1384053564002 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((1384053564004 : Int)-1) * 84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000 < (106235331358296167910311264200691270396366918542983539616876731055652280692991273197053118765952088820667840384333312243811242250891775832926254620567219794875705947626416509 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (106235331358296167910311264200691270396366918542983539616876731055652280692991273197053118765952088820667840384333312243811242250891775832926254620567219794875705947626416509 : Int) * 1099511627776 ≤ (1384053564004 : Int) * 84394842184582759410421685489947790880193518163123945153193619214670229799498364817889029231354019102126472251260890528977380687284235823542119727366144000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2))))) + ((q11EdgeS005G024082F01LogUp - q11EdgeS005G024082F01LogDown) / q11EdgeS005G024082F01LogDown)) + ((q11EdgeS005G024082F01LogK : Rat) * L2.hi))) = N3.frac (1384053564004) 1099511627776 := root129_rup_cert (1384053564004 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G024082F01LogPositive.lo = N3.frac (692026782001) (549755813888) := by simp only [q11EdgeS005G024082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G024082F01LogPositive.hi = N3.frac (346013391001) (274877906944) := by simp only [q11EdgeS005G024082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (1384053564002 : Int) * 549755813888 = (692026782001 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2))))) + ((q11EdgeS005G024082F01LogK : Rat) * L2.lo))) = q11EdgeS005G024082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (1384053564004 : Int) * 274877906944 = (346013391001 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G024082F01LogY * q11EdgeS005G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F01LogY) * q11EdgeS005G024082F01LogP6) / ((1 : Rat) - (q11EdgeS005G024082F01LogY ^ 2))))) + ((q11EdgeS005G024082F01LogUp - q11EdgeS005G024082F01LogDown) / q11EdgeS005G024082F01LogDown)) + ((q11EdgeS005G024082F01LogK : Rat) * L2.hi))) = q11EdgeS005G024082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G024082F01LogValue : QI := ⟨((692026782001 : Rat) / 549755813888), ((346013391001 : Rat) / 274877906944)⟩
theorem q11EdgeS005G024082F01LogValue_exact : logI q11EdgeS005G024082F01LogArgument = q11EdgeS005G024082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082F01LogArgument q11EdgeS005G024082F01LogK q11EdgeS005G024082F01LogPositive q11EdgeS005G024082F01LogValue q11EdgeS005G024082F01LogK_exact q11EdgeS005G024082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F01LogArgument = N3.frac (4630683007591850925965480259516314861349963161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (4630683007591850925965480259516314861349963161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F01LogPositive.lo = N3.frac (692026782001) (549755813888) := by simp only [q11EdgeS005G024082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082F01LogPositive.hi = N3.frac (346013391001) (274877906944) := by simp only [q11EdgeS005G024082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082F01LogValue.lo = N3.frac (692026782001) (549755813888) := by simp only [q11EdgeS005G024082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082F01LogValue.hi = N3.frac (346013391001) (274877906944) := by simp only [q11EdgeS005G024082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (692026782001 : Int) * 549755813888 = (692026782001 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082F01LogPositive.lo = q11EdgeS005G024082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (346013391001 : Int) * 274877906944 = (346013391001 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082F01LogPositive.hi = q11EdgeS005G024082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082F01AtanMagnitude : Rat := ((61732618174584088316869 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082F01AtanReduced : Rat := ((28631571051950000000000 : Rat) / 61732618174584088316869)
def q11EdgeS005G024082F01AtanRatio : Rat := ((-4469476070684088316869 : Rat) / 152096807401118176633738)
def q11EdgeS005G024082F01AtanDown : Rat := ((-32309954389 : Rat) / 1099511627776)
def q11EdgeS005G024082F01AtanUp : Rat := ((-8077488597 : Rat) / 274877906944)
def q11EdgeS005G024082F01AtanIndex : Nat := 2
theorem q11EdgeS005G024082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082F01AtanArgument = q11EdgeS005G024082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082F01AtanArgument = N3.frac (61732618174584088316869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 28631571051950000000000 ≤ (61732618174584088316869 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G024082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082F01AtanMagnitude = N3.frac (61732618174584088316869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (61732618174584088316869 : Int) * 28631571051950000000000 = (61732618174584088316869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082F01AtanArgument = q11EdgeS005G024082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082F01AtanMagnitude = q11EdgeS005G024082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G024082F01AtanMagnitude = N3.frac (61732618174584088316869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 28631571051950000000000 < (61732618174584088316869 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (61732618174584088316869 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (61732618174584088316869 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 28631571051950000000000 * (61732618174584088316869 : Int) = (28631571051950000000000 : Int) * 1 * (61732618174584088316869 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G024082F01AtanMagnitude) = N3.frac (28631571051950000000000) (61732618174584088316869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G024082F01AtanReduced = N3.frac (28631571051950000000000) (61732618174584088316869) := by simp only [q11EdgeS005G024082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (61732618174584088316869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (61732618174584088316869 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (28631571051950000000000 : Int) * 61732618174584088316869 = (28631571051950000000000 : Int) * 61732618174584088316869 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G024082F01AtanMagnitude) = q11EdgeS005G024082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G024082F01AtanIndex_exact : atIdx q11EdgeS005G024082F01AtanReduced = q11EdgeS005G024082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G024082F01AtanReduced = N3.frac (28631571051950000000000) (61732618174584088316869) := by simp only [q11EdgeS005G024082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (61732618174584088316869 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 61732618174584088316869 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (61732618174584088316869 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 61732618174584088316869 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (61732618174584088316869 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (28631571051950000000000 : Int) * 8 < (5 : Int) * 61732618174584088316869 := by decide +kernel
  have hBridge37 : q11EdgeS005G024082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G024082F01AtanIndex]
theorem q11EdgeS005G024082F01AtanRatio_exact : (q11EdgeS005G024082F01AtanReduced - (q11EdgeS005G024082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082F01AtanReduced * ((q11EdgeS005G024082F01AtanIndex : Rat) / 4)) = q11EdgeS005G024082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G024082F01AtanReduced = N3.frac (28631571051950000000000) (61732618174584088316869) := by simp only [q11EdgeS005G024082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G024082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G024082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G024082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (61732618174584088316869 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (123465236349168176633738 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((28631571051950000000000 : Int) * 2 - (1 : Int) * 61732618174584088316869) * (123465236349168176633738 : Int) = (-4469476070684088316869 : Int) * 61732618174584088316869 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082F01AtanReduced - ((q11EdgeS005G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4469476070684088316869) (123465236349168176633738) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (61732618174584088316869 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61732618174584088316869 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28631571051950000000000 : Int) * (1 : Int) * (61732618174584088316869 : Int) = (14315785525975000000000 : Int) * 61732618174584088316869 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F01AtanReduced * ((q11EdgeS005G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (14315785525975000000000) (61732618174584088316869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (61732618174584088316869 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61732618174584088316869 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 61732618174584088316869 + (14315785525975000000000 : Int) * 1) * (61732618174584088316869 : Int) = (76048403700559088316869 : Int) * 1 * 61732618174584088316869 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082F01AtanReduced * ((q11EdgeS005G024082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (76048403700559088316869) (61732618174584088316869) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (123465236349168176633738 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (61732618174584088316869 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (152096807401118176633738 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (76048403700559088316869 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-4469476070684088316869 : Int) * 61732618174584088316869 * (152096807401118176633738 : Int) = (-4469476070684088316869 : Int) * 123465236349168176633738 * (76048403700559088316869 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082F01AtanReduced - ((q11EdgeS005G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082F01AtanReduced * ((q11EdgeS005G024082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4469476070684088316869) (152096807401118176633738) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082F01AtanRatio = N3.frac (-4469476070684088316869) (152096807401118176633738) := by simp only [q11EdgeS005G024082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (152096807401118176633738 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (152096807401118176633738 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-4469476070684088316869 : Int) * 152096807401118176633738 = (-4469476070684088316869 : Int) * 152096807401118176633738 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082F01AtanReduced - ((q11EdgeS005G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082F01AtanReduced * ((q11EdgeS005G024082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082F01AtanDown_exact : rdn q11EdgeS005G024082F01AtanRatio = q11EdgeS005G024082F01AtanDown := by
  have hBridge1 : q11EdgeS005G024082F01AtanRatio = N3.frac (-4469476070684088316869) (152096807401118176633738) := by simp only [q11EdgeS005G024082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (152096807401118176633738 : Nat) := by decide +kernel
  have hInt3 : (-32309954389 : Int) * 152096807401118176633738 ≤ (-4469476070684088316869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4469476070684088316869 : Int) * 1099511627776 < ((-32309954389 : Int)+1) * 152096807401118176633738 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082F01AtanRatio) = N3.frac (-32309954389) 1099511627776 := root129_rdn_cert (-32309954389 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-32309954389 : Int) * 1099511627776 = (-32309954389 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082F01AtanRatio) = q11EdgeS005G024082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082F01AtanUp_exact : rup q11EdgeS005G024082F01AtanRatio = q11EdgeS005G024082F01AtanUp := by
  have hBridge1 : q11EdgeS005G024082F01AtanRatio = N3.frac (-4469476070684088316869) (152096807401118176633738) := by simp only [q11EdgeS005G024082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (152096807401118176633738 : Nat) := by decide +kernel
  have hInt3 : ((-32309954388 : Int)-1) * 152096807401118176633738 < (-4469476070684088316869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-4469476070684088316869 : Int) * 1099511627776 ≤ (-32309954388 : Int) * 152096807401118176633738 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082F01AtanRatio) = N3.frac (-32309954388) 1099511627776 := root129_rup_cert (-32309954388 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082F01AtanUp = N3.frac (-8077488597) (274877906944) := by simp only [q11EdgeS005G024082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-32309954388 : Int) * 274877906944 = (-8077488597 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082F01AtanRatio) = q11EdgeS005G024082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082F01AtanH0 : Rat := ((8944921710151836157531828161072291145881705662857728937136245284313351123815739604126811860305690341914153462256943021533373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G024082F01AtanH1 : Rat := ((2465787596498459609271723246404332633881906512922283859214939862258870766929663766464271952074388827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G024082F01AtanH2 : Rat := ((1223670296308173363048737683652604941899645985168631952016395754557676575693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G024082F01AtanH3 : Rat := ((144591553846788508091355916396663395466868359216015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G024082F01AtanH4 : Rat := ((13288788617387347578498047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082F01AtanP1 : Rat := ((1043933152619260363321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082F01AtanP2 : Rat := ((1089796427137587950364196833164456922149041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082F01AtanP3 : Rat := ((1137674619894948258116065966191913894283046200660900541771725161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082F01AtanP4 : Rat := ((1187656252601852042429240559100101205782702701403625560762162651617041732245817219681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082F01AtanP5 : Rat := ((1239833736006628046177475081179828351334175303656068316922749320663475477768982020223226737254214131720601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082F01AtanP6 : Rat := ((1294303540753114998954750396437485673645093504249854355638463004390059403786349085340754695780219542645036234411983926120475921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082F01AtanH6_exact : hsum (-q11EdgeS005G024082F01AtanDown ^ 2) 6 0 = q11EdgeS005G024082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge8 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (-1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082F01AtanH5_exact : hsum (-q11EdgeS005G024082F01AtanDown ^ 2) 5 1 = q11EdgeS005G024082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge8 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (-1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1043933152619260363321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH6)) = q11EdgeS005G024082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F01AtanDown ^ 2) 5 0 q11EdgeS005G024082F01AtanH6 q11EdgeS005G024082F01AtanH5 q11EdgeS005G024082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_374a79365a4dc2dc : q11EdgeS005G024082F01AtanH4 = N3.frac (13288788617387347578498047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanH4_exact : hsum (-q11EdgeS005G024082F01AtanDown ^ 2) 4 2 = q11EdgeS005G024082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge8 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (-1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F01AtanH4 = N3.frac (13288788617387347578498047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_374a79365a4dc2dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1043933152619260363321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1043933152619260363321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH5) = N3.frac (-1043933152619260363321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1043933152619260363321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288788617387347578498047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH5)) = N3.frac (13288788617387347578498047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288788617387347578498047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288788617387347578498047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH5)) = q11EdgeS005G024082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F01AtanDown ^ 2) 4 1 q11EdgeS005G024082F01AtanH5 q11EdgeS005G024082F01AtanH4 q11EdgeS005G024082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81b1a977fbcf8413 : q11EdgeS005G024082F01AtanH3 = N3.frac (144591553846788508091355916396663395466868359216015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanH3_exact : hsum (-q11EdgeS005G024082F01AtanDown ^ 2) 3 3 = q11EdgeS005G024082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge8 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (-1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F01AtanH3 = N3.frac (144591553846788508091355916396663395466868359216015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81b1a977fbcf8413
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F01AtanH4 = N3.frac (13288788617387347578498047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_374a79365a4dc2dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1043933152619260363321 : Int) * (13288788617387347578498047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-13872606995840115829840291749803354152708934087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH4) = N3.frac (-13872606995840115829840291749803354152708934087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-13872606995840115829840291749803354152708934087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144591553846788508091355916396663395466868359216015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH4)) = N3.frac (144591553846788508091355916396663395466868359216015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144591553846788508091355916396663395466868359216015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144591553846788508091355916396663395466868359216015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH4)) = q11EdgeS005G024082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F01AtanDown ^ 2) 3 2 q11EdgeS005G024082F01AtanH4 q11EdgeS005G024082F01AtanH3 q11EdgeS005G024082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_995362119d20f182 : q11EdgeS005G024082F01AtanH2 = N3.frac (1223670296308173363048737683652604941899645985168631952016395754557676575693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanH2_exact : hsum (-q11EdgeS005G024082F01AtanDown ^ 2) 2 4 = q11EdgeS005G024082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge8 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (-1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F01AtanH2 = N3.frac (1223670296308173363048737683652604941899645985168631952016395754557676575693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_995362119d20f182
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F01AtanH3 = N3.frac (144591553846788508091355916396663395466868359216015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81b1a977fbcf8413
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1043933152619260363321 : Int) * (144591553846788508091355916396663395466868359216015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-150943916649395470497496872447517913760071073234397192375468587621785815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH3) = N3.frac (-150943916649395470497496872447517913760071073234397192375468587621785815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-150943916649395470497496872447517913760071073234397192375468587621785815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223670296308173363048737683652604941899645985168631952016395754557676575693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH3)) = N3.frac (1223670296308173363048737683652604941899645985168631952016395754557676575693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223670296308173363048737683652604941899645985168631952016395754557676575693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223670296308173363048737683652604941899645985168631952016395754557676575693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH3)) = q11EdgeS005G024082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F01AtanDown ^ 2) 2 3 q11EdgeS005G024082F01AtanH3 q11EdgeS005G024082F01AtanH2 q11EdgeS005G024082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0ea100541ceb4e85 : q11EdgeS005G024082F01AtanH1 = N3.frac (2465787596498459609271723246404332633881906512922283859214939862258870766929663766464271952074388827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanH1_exact : hsum (-q11EdgeS005G024082F01AtanDown ^ 2) 1 5 = q11EdgeS005G024082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge8 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (-1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F01AtanH1 = N3.frac (2465787596498459609271723246404332633881906512922283859214939862258870766929663766464271952074388827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ea100541ceb4e85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F01AtanH2 = N3.frac (1223670296308173363048737683652604941899645985168631952016395754557676575693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_995362119d20f182
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1043933152619260363321 : Int) * (1223670296308173363048737683652604941899645985168631952016395754557676575693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1277429990191535894526824221500058484217210399650090073893194775793016346976068812249258337356453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH2) = N3.frac (-1277429990191535894526824221500058484217210399650090073893194775793016346976068812249258337356453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1277429990191535894526824221500058484217210399650090073893194775793016346976068812249258337356453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465787596498459609271723246404332633881906512922283859214939862258870766929663766464271952074388827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH2)) = N3.frac (2465787596498459609271723246404332633881906512922283859214939862258870766929663766464271952074388827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465787596498459609271723246404332633881906512922283859214939862258870766929663766464271952074388827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465787596498459609271723246404332633881906512922283859214939862258870766929663766464271952074388827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH2)) = q11EdgeS005G024082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F01AtanDown ^ 2) 1 4 q11EdgeS005G024082F01AtanH2 q11EdgeS005G024082F01AtanH1 q11EdgeS005G024082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_96cb77695228c52b : q11EdgeS005G024082F01AtanH0 = N3.frac (8944921710151836157531828161072291145881705662857728937136245284313351123815739604126811860305690341914153462256943021533373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanH0_exact : hsum (-q11EdgeS005G024082F01AtanDown ^ 2) 0 6 = q11EdgeS005G024082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge8 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (-1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F01AtanH0 = N3.frac (8944921710151836157531828161072291145881705662857728937136245284313351123815739604126811860305690341914153462256943021533373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96cb77695228c52b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F01AtanH1 = N3.frac (2465787596498459609271723246404332633881906512922283859214939862258870766929663766464271952074388827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ea100541ceb4e85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1043933152619260363321 : Int) * (2465787596498459609271723246404332633881906512922283859214939862258870766929663766464271952074388827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2574117419302105625931769918144998670724909295530534821989386099992886472615135264909288809987244011251028628627043014467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH1) = N3.frac (-2574117419302105625931769918144998670724909295530534821989386099992886472615135264909288809987244011251028628627043014467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2574117419302105625931769918144998670724909295530534821989386099992886472615135264909288809987244011251028628627043014467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944921710151836157531828161072291145881705662857728937136245284313351123815739604126811860305690341914153462256943021533373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH1)) = N3.frac (8944921710151836157531828161072291145881705662857728937136245284313351123815739604126811860305690341914153462256943021533373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944921710151836157531828161072291145881705662857728937136245284313351123815739604126811860305690341914153462256943021533373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944921710151836157531828161072291145881705662857728937136245284313351123815739604126811860305690341914153462256943021533373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082F01AtanDown ^ 2)) * q11EdgeS005G024082F01AtanH1)) = q11EdgeS005G024082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F01AtanDown ^ 2) 0 5 q11EdgeS005G024082F01AtanH1 q11EdgeS005G024082F01AtanH0 q11EdgeS005G024082F01AtanH1_exact hBridge33
theorem q11EdgeS005G024082F01AtanP0_exact : (q11EdgeS005G024082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G024082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b04dc646c87b1674 : q11EdgeS005G024082F01AtanP1 = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanP1_exact : (q11EdgeS005G024082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G024082F01AtanP1 = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b04dc646c87b1674
  have hBridge2 : q11EdgeS005G024082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge10 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1043933152619260363321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F01AtanP0 * (q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1043933152619260363321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1043933152619260363321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F01AtanP0 * (q11EdgeS005G024082F01AtanDown ^ 2)) = q11EdgeS005G024082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01AtanDown ^ 2) 0 q11EdgeS005G024082F01AtanP0 q11EdgeS005G024082F01AtanP1 q11EdgeS005G024082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_13256a4322e67076 : q11EdgeS005G024082F01AtanP2 = N3.frac (1089796427137587950364196833164456922149041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanP2_exact : (q11EdgeS005G024082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G024082F01AtanP2 = N3.frac (1089796427137587950364196833164456922149041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13256a4322e67076
  have hBridge2 : q11EdgeS005G024082F01AtanP1 = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b04dc646c87b1674
  have hBridge3 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge10 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1043933152619260363321 : Int) * (1043933152619260363321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1089796427137587950364196833164456922149041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F01AtanP1 * (q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (1089796427137587950364196833164456922149041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1089796427137587950364196833164456922149041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1089796427137587950364196833164456922149041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F01AtanP1 * (q11EdgeS005G024082F01AtanDown ^ 2)) = q11EdgeS005G024082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01AtanDown ^ 2) 1 q11EdgeS005G024082F01AtanP1 q11EdgeS005G024082F01AtanP2 q11EdgeS005G024082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ab0e221a5dd1dd59 : q11EdgeS005G024082F01AtanP3 = N3.frac (1137674619894948258116065966191913894283046200660900541771725161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanP3_exact : (q11EdgeS005G024082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G024082F01AtanP3 = N3.frac (1137674619894948258116065966191913894283046200660900541771725161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab0e221a5dd1dd59
  have hBridge2 : q11EdgeS005G024082F01AtanP2 = N3.frac (1089796427137587950364196833164456922149041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13256a4322e67076
  have hBridge3 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge10 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1089796427137587950364196833164456922149041 : Int) * (1043933152619260363321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1137674619894948258116065966191913894283046200660900541771725161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F01AtanP2 * (q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (1137674619894948258116065966191913894283046200660900541771725161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1137674619894948258116065966191913894283046200660900541771725161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1137674619894948258116065966191913894283046200660900541771725161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F01AtanP2 * (q11EdgeS005G024082F01AtanDown ^ 2)) = q11EdgeS005G024082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01AtanDown ^ 2) 2 q11EdgeS005G024082F01AtanP2 q11EdgeS005G024082F01AtanP3 q11EdgeS005G024082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c16e709968a51c00 : q11EdgeS005G024082F01AtanP4 = N3.frac (1187656252601852042429240559100101205782702701403625560762162651617041732245817219681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanP4_exact : (q11EdgeS005G024082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G024082F01AtanP4 = N3.frac (1187656252601852042429240559100101205782702701403625560762162651617041732245817219681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c16e709968a51c00
  have hBridge2 : q11EdgeS005G024082F01AtanP3 = N3.frac (1137674619894948258116065966191913894283046200660900541771725161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ab0e221a5dd1dd59
  have hBridge3 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge10 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1137674619894948258116065966191913894283046200660900541771725161 : Int) * (1043933152619260363321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1187656252601852042429240559100101205782702701403625560762162651617041732245817219681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F01AtanP3 * (q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (1187656252601852042429240559100101205782702701403625560762162651617041732245817219681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1187656252601852042429240559100101205782702701403625560762162651617041732245817219681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1187656252601852042429240559100101205782702701403625560762162651617041732245817219681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F01AtanP3 * (q11EdgeS005G024082F01AtanDown ^ 2)) = q11EdgeS005G024082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01AtanDown ^ 2) 3 q11EdgeS005G024082F01AtanP3 q11EdgeS005G024082F01AtanP4 q11EdgeS005G024082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c704ed412cefb056 : q11EdgeS005G024082F01AtanP5 = N3.frac (1239833736006628046177475081179828351334175303656068316922749320663475477768982020223226737254214131720601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanP5_exact : (q11EdgeS005G024082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G024082F01AtanP5 = N3.frac (1239833736006628046177475081179828351334175303656068316922749320663475477768982020223226737254214131720601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c704ed412cefb056
  have hBridge2 : q11EdgeS005G024082F01AtanP4 = N3.frac (1187656252601852042429240559100101205782702701403625560762162651617041732245817219681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c16e709968a51c00
  have hBridge3 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge10 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1187656252601852042429240559100101205782702701403625560762162651617041732245817219681 : Int) * (1043933152619260363321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1239833736006628046177475081179828351334175303656068316922749320663475477768982020223226737254214131720601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F01AtanP4 * (q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (1239833736006628046177475081179828351334175303656068316922749320663475477768982020223226737254214131720601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1239833736006628046177475081179828351334175303656068316922749320663475477768982020223226737254214131720601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1239833736006628046177475081179828351334175303656068316922749320663475477768982020223226737254214131720601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F01AtanP4 * (q11EdgeS005G024082F01AtanDown ^ 2)) = q11EdgeS005G024082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01AtanDown ^ 2) 4 q11EdgeS005G024082F01AtanP4 q11EdgeS005G024082F01AtanP5 q11EdgeS005G024082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2177f7de80b369bf : q11EdgeS005G024082F01AtanP6 = N3.frac (1294303540753114998954750396437485673645093504249854355638463004390059403786349085340754695780219542645036234411983926120475921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanP6_exact : (q11EdgeS005G024082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G024082F01AtanP6 = N3.frac (1294303540753114998954750396437485673645093504249854355638463004390059403786349085340754695780219542645036234411983926120475921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2177f7de80b369bf
  have hBridge2 : q11EdgeS005G024082F01AtanP5 = N3.frac (1239833736006628046177475081179828351334175303656068316922749320663475477768982020223226737254214131720601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c704ed412cefb056
  have hBridge3 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-32309954389 : Int) * (-32309954389 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1043933152619260363321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F01AtanDown ^ 2) = (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanDown) := pow_two q11EdgeS005G024082F01AtanDown
  have hBridge10 : (q11EdgeS005G024082F01AtanDown ^ 2) = N3.frac (1043933152619260363321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1239833736006628046177475081179828351334175303656068316922749320663475477768982020223226737254214131720601 : Int) * (1043933152619260363321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1294303540753114998954750396437485673645093504249854355638463004390059403786349085340754695780219542645036234411983926120475921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F01AtanP5 * (q11EdgeS005G024082F01AtanDown ^ 2)) = N3.frac (1294303540753114998954750396437485673645093504249854355638463004390059403786349085340754695780219542645036234411983926120475921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1294303540753114998954750396437485673645093504249854355638463004390059403786349085340754695780219542645036234411983926120475921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1294303540753114998954750396437485673645093504249854355638463004390059403786349085340754695780219542645036234411983926120475921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F01AtanP5 * (q11EdgeS005G024082F01AtanDown ^ 2)) = q11EdgeS005G024082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F01AtanDown ^ 2) 5 q11EdgeS005G024082F01AtanP5 q11EdgeS005G024082F01AtanP6 q11EdgeS005G024082F01AtanP5_exact hBridge19
def q11EdgeS005G024082F01AtanSeries : QI := ⟨((-4542091660599099932354110455926457734562441702351490818979511448052903214701681122908826310699185509801606208692636468325590772815963904225602309540718154387021 : Rat) / (45045 * 2 ^ 520)), ((-4542091660458480768615321689478801053447923133981485642320342422825498394253694201137556356458597634551143059339311567367742812710491105847609470234570736234931 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G024082F01AtanShifted : QI := ⟨((6403310811876744227110847830095303700596807915917671832674175259940620721394151850126171809644465972474895214594423435383236347255174694732158044857960731450693641748079600963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1280662162378030943122162721913301087760738048582653092414411160573002730409565266208835290246700613007025732884325866565255136048759613667255543894399287332130128087015720281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G024082F01AtanPositive : QI := ⟨((3351612433314068442872431003659778603625148514203732219163145304761520700427375064312885899293276857290309632315244752316790707043186805414165210501323701496566855859413482151 : Rat) / (859165191650390625 * 2 ^ 520)), ((16758062166583752702935845737736435611599996962961054327119406387214001359511687232320379311484945661674140062057839835406423713547820372374250822781208916457834869746698132157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G024082F01AtanValue : QI := ⟨((78101471749 : Rat) / 68719476736), ((624811773993 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c6d9da6309d2cd35 : q11EdgeS005G024082F01AtanSeries.lo = N3.frac (-4542091660599099932354110455926457734562441702351490818979511448052903214701681122908826310699185509801606208692636468325590772815963904225602309540718154387021) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd6c59212d32f6da : q11EdgeS005G024082F01AtanSeries.hi = N3.frac (-4542091660458480768615321689478801053447923133981485642320342422825498394253694201137556356458597634551143059339311567367742812710491105847609470234570736234931) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanSeries_exact : atser q11EdgeS005G024082F01AtanRatio = q11EdgeS005G024082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082F01AtanRatio q11EdgeS005G024082F01AtanDown q11EdgeS005G024082F01AtanUp q11EdgeS005G024082F01AtanH0 q11EdgeS005G024082F01AtanP6 q11EdgeS005G024082F01AtanSeries
    q11EdgeS005G024082F01AtanDown_exact q11EdgeS005G024082F01AtanUp_exact q11EdgeS005G024082F01AtanH0_exact q11EdgeS005G024082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F01AtanDown = N3.frac (-32309954389) (1099511627776) := by simp only [q11EdgeS005G024082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082F01AtanUp = N3.frac (-8077488597) (274877906944) := by simp only [q11EdgeS005G024082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082F01AtanH0 = N3.frac (8944921710151836157531828161072291145881705662857728937136245284313351123815739604126811860305690341914153462256943021533373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96cb77695228c52b
  have hBridge7 : q11EdgeS005G024082F01AtanP6 = N3.frac (1294303540753114998954750396437485673645093504249854355638463004390059403786349085340754695780219542645036234411983926120475921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2177f7de80b369bf
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-32309954389 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-32309954389 : Int) * (8944921710151836157531828161072291145881705662857728937136245284313351123815739604126811860305690341914153462256943021533373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-289010012468181704514454386700031472255166455156456233354997533414880711994228438249638207378461094544404113319068262024315126471324097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanH0) = N3.frac (-289010012468181704514454386700031472255166455156456233354997533414880711994228438249638207378461094544404113319068262024315126471324097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G024082F01AtanDown) = N3.frac (32309954389) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-32309954389) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (32309954389 : Int) * (1294303540753114998954750396437485673645093504249854355638463004390059403786349085340754695780219542645036234411983926120475921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (41818888367254348325899767983774830205313910495952971890571724645906726101337472848191652743496464191267561151103512887953722726482767269 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G024082F01AtanDown) * q11EdgeS005G024082F01AtanP6) = N3.frac (41818888367254348325899767983774830205313910495952971890571724645906726101337472848191652743496464191267561151103512887953722726482767269) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (41818888367254348325899767983774830205313910495952971890571724645906726101337472848191652743496464191267561151103512887953722726482767269 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (41818888367254348325899767983774830205313910495952971890571724645906726101337472848191652743496464191267561151103512887953722726482767269 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G024082F01AtanDown) * q11EdgeS005G024082F01AtanP6) / (13 : Rat)) = N3.frac (41818888367254348325899767983774830205313910495952971890571724645906726101337472848191652743496464191267561151103512887953722726482767269) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-289010012468181704514454386700031472255166455156456233354997533414880711994228438249638207378461094544404113319068262024315126471324097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (41818888367254348325899767983774830205313910495952971890571724645906726101337472848191652743496464191267561151103512887953722726482767269 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4542091660599099932354110455926457734562441702351490818979511448052903214701681122908826310699185509801606208692636468325590772815963904225602309540718154387021 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanH0) - (((-q11EdgeS005G024082F01AtanDown) * q11EdgeS005G024082F01AtanP6) / (13 : Rat))) = N3.frac (-4542091660599099932354110455926457734562441702351490818979511448052903214701681122908826310699185509801606208692636468325590772815963904225602309540718154387021) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-289010012468181704514454386700031472255166455156456233354997533414880711994228438249638207378461094544404113319068262024315126471324097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (41818888367254348325899767983774830205313910495952971890571724645906726101337472848191652743496464191267561151103512887953722726482767269 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4542091660599099932064305559541385100663956310223931245656686048315949119500019071112692698816916822963638055180205971480106574038816559912083011046192577212851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanH0) + (((-q11EdgeS005G024082F01AtanDown) * q11EdgeS005G024082F01AtanP6) / (13 : Rat))) = N3.frac (-4542091660599099932064305559541385100663956310223931245656686048315949119500019071112692698816916822963638055180205971480106574038816559912083011046192577212851) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-8077488597 : Int) * 1099511627776 - (-32309954389 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G024082F01AtanUp - q11EdgeS005G024082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-4542091660599099932064305559541385100663956310223931245656686048315949119500019071112692698816916822963638055180205971480106574038816559912083011046192577212851 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-4542091660458480768615321689478801053447923133981485642320342422825498394253694201137556356458597634551143059339311567367742812710491105847609470234570736234931 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanH0) + (((-q11EdgeS005G024082F01AtanDown) * q11EdgeS005G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G024082F01AtanUp - q11EdgeS005G024082F01AtanDown)) = N3.frac (-4542091660458480768615321689478801053447923133981485642320342422825498394253694201137556356458597634551143059339311567367742812710491105847609470234570736234931) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G024082F01AtanSeries.lo = N3.frac (-4542091660599099932354110455926457734562441702351490818979511448052903214701681122908826310699185509801606208692636468325590772815963904225602309540718154387021) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6d9da6309d2cd35
  have hBridge53 : q11EdgeS005G024082F01AtanSeries.hi = N3.frac (-4542091660458480768615321689478801053447923133981485642320342422825498394253694201137556356458597634551143059339311567367742812710491105847609470234570736234931) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd6c59212d32f6da
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-4542091660599099932354110455926457734562441702351490818979511448052903214701681122908826310699185509801606208692636468325590772815963904225602309540718154387021 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4542091660599099932354110455926457734562441702351490818979511448052903214701681122908826310699185509801606208692636468325590772815963904225602309540718154387021 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanH0) - (((-q11EdgeS005G024082F01AtanDown) * q11EdgeS005G024082F01AtanP6) / (13 : Rat))) = q11EdgeS005G024082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-4542091660458480768615321689478801053447923133981485642320342422825498394253694201137556356458597634551143059339311567367742812710491105847609470234570736234931 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-4542091660458480768615321689478801053447923133981485642320342422825498394253694201137556356458597634551143059339311567367742812710491105847609470234570736234931 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G024082F01AtanDown * q11EdgeS005G024082F01AtanH0) + (((-q11EdgeS005G024082F01AtanDown) * q11EdgeS005G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G024082F01AtanUp - q11EdgeS005G024082F01AtanDown)) = q11EdgeS005G024082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_62f5ca9d3468cd59 : q11EdgeS005G024082F01AtanShifted.lo = N3.frac (6403310811876744227110847830095303700596807915917671832674175259940620721394151850126171809644465972474895214594423435383236347255174694732158044857960731450693641748079600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74c1a4ef2bd29f90 : q11EdgeS005G024082F01AtanShifted.hi = N3.frac (1280662162378030943122162721913301087760738048582653092414411160573002730409565266208835290246700613007025732884325866565255136048759613667255543894399287332130128087015720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanShifted_exact : atanS q11EdgeS005G024082F01AtanReduced = q11EdgeS005G024082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082F01AtanReduced q11EdgeS005G024082F01AtanRatio q11EdgeS005G024082F01AtanIndex q11EdgeS005G024082F01AtanSeries q11EdgeS005G024082F01AtanShifted
    q11EdgeS005G024082F01AtanIndex_exact q11EdgeS005G024082F01AtanRatio_exact q11EdgeS005G024082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082F01AtanSeries.lo = N3.frac (-4542091660599099932354110455926457734562441702351490818979511448052903214701681122908826310699185509801606208692636468325590772815963904225602309540718154387021) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6d9da6309d2cd35
  have hBridge9 : q11EdgeS005G024082F01AtanSeries.hi = N3.frac (-4542091660458480768615321689478801053447923133981485642320342422825498394253694201137556356458597634551143059339311567367742812710491105847609470234570736234931) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd6c59212d32f6da
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4542091660599099932354110455926457734562441702351490818979511448052903214701681122908826310699185509801606208692636468325590772815963904225602309540718154387021 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (6403310811876744227110847830095303700596807915917671832674175259940620721394151850126171809644465972474895214594423435383236347255174694732158044857960731450693641748079600963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G024082F01AtanSeries.lo) = N3.frac (6403310811876744227110847830095303700596807915917671832674175259940620721394151850126171809644465972474895214594423435383236347255174694732158044857960731450693641748079600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-4542091660458480768615321689478801053447923133981485642320342422825498394253694201137556356458597634551143059339311567367742812710491105847609470234570736234931 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1280662162378030943122162721913301087760738048582653092414411160573002730409565266208835290246700613007025732884325866565255136048759613667255543894399287332130128087015720281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G024082F01AtanSeries.hi) = N3.frac (1280662162378030943122162721913301087760738048582653092414411160573002730409565266208835290246700613007025732884325866565255136048759613667255543894399287332130128087015720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082F01AtanShifted.lo = N3.frac (6403310811876744227110847830095303700596807915917671832674175259940620721394151850126171809644465972474895214594423435383236347255174694732158044857960731450693641748079600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62f5ca9d3468cd59
  have hBridge21 : q11EdgeS005G024082F01AtanShifted.hi = N3.frac (1280662162378030943122162721913301087760738048582653092414411160573002730409565266208835290246700613007025732884325866565255136048759613667255543894399287332130128087015720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74c1a4ef2bd29f90
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6403310811876744227110847830095303700596807915917671832674175259940620721394151850126171809644465972474895214594423435383236347255174694732158044857960731450693641748079600963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (6403310811876744227110847830095303700596807915917671832674175259940620721394151850126171809644465972474895214594423435383236347255174694732158044857960731450693641748079600963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G024082F01AtanSeries.lo) = q11EdgeS005G024082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1280662162378030943122162721913301087760738048582653092414411160573002730409565266208835290246700613007025732884325866565255136048759613667255543894399287332130128087015720281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1280662162378030943122162721913301087760738048582653092414411160573002730409565266208835290246700613007025732884325866565255136048759613667255543894399287332130128087015720281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G024082F01AtanSeries.hi) = q11EdgeS005G024082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_938a50e56148782c : q11EdgeS005G024082F01AtanPositive.lo = N3.frac (3351612433314068442872431003659778603625148514203732219163145304761520700427375064312885899293276857290309632315244752316790707043186805414165210501323701496566855859413482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ed603e17ada35c2 : q11EdgeS005G024082F01AtanPositive.hi = N3.frac (16758062166583752702935845737736435611599996962961054327119406387214001359511687232320379311484945661674140062057839835406423713547820372374250822781208916457834869746698132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F01AtanPositive_exact : atanP q11EdgeS005G024082F01AtanMagnitude = q11EdgeS005G024082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082F01AtanMagnitude q11EdgeS005G024082F01AtanReduced q11EdgeS005G024082F01AtanShifted q11EdgeS005G024082F01AtanPositive
    q11EdgeS005G024082F01AtanReduced_exact q11EdgeS005G024082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F01AtanMagnitude = N3.frac (61732618174584088316869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 28631571051950000000000 < (61732618174584088316869 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G024082F01AtanShifted.lo = N3.frac (6403310811876744227110847830095303700596807915917671832674175259940620721394151850126171809644465972474895214594423435383236347255174694732158044857960731450693641748079600963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62f5ca9d3468cd59
  have hBridge24 : q11EdgeS005G024082F01AtanShifted.hi = N3.frac (1280662162378030943122162721913301087760738048582653092414411160573002730409565266208835290246700613007025732884325866565255136048759613667255543894399287332130128087015720281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74c1a4ef2bd29f90
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1280662162378030943122162721913301087760738048582653092414411160573002730409565266208835290246700613007025732884325866565255136048759613667255543894399287332130128087015720281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3351612433314068442872431003659778603625148514203732219163145304761520700427375064312885899293276857290309632315244752316790707043186805414165210501323701496566855859413482151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082F01AtanShifted.hi) = N3.frac (3351612433314068442872431003659778603625148514203732219163145304761520700427375064312885899293276857290309632315244752316790707043186805414165210501323701496566855859413482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (6403310811876744227110847830095303700596807915917671832674175259940620721394151850126171809644465972474895214594423435383236347255174694732158044857960731450693641748079600963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16758062166583752702935845737736435611599996962961054327119406387214001359511687232320379311484945661674140062057839835406423713547820372374250822781208916457834869746698132157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082F01AtanShifted.lo) = N3.frac (16758062166583752702935845737736435611599996962961054327119406387214001359511687232320379311484945661674140062057839835406423713547820372374250822781208916457834869746698132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G024082F01AtanPositive.lo = N3.frac (3351612433314068442872431003659778603625148514203732219163145304761520700427375064312885899293276857290309632315244752316790707043186805414165210501323701496566855859413482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_938a50e56148782c
  have hBridge46 : q11EdgeS005G024082F01AtanPositive.hi = N3.frac (16758062166583752702935845737736435611599996962961054327119406387214001359511687232320379311484945661674140062057839835406423713547820372374250822781208916457834869746698132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ed603e17ada35c2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3351612433314068442872431003659778603625148514203732219163145304761520700427375064312885899293276857290309632315244752316790707043186805414165210501323701496566855859413482151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3351612433314068442872431003659778603625148514203732219163145304761520700427375064312885899293276857290309632315244752316790707043186805414165210501323701496566855859413482151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082F01AtanShifted.hi) = q11EdgeS005G024082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16758062166583752702935845737736435611599996962961054327119406387214001359511687232320379311484945661674140062057839835406423713547820372374250822781208916457834869746698132157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16758062166583752702935845737736435611599996962961054327119406387214001359511687232320379311484945661674140062057839835406423713547820372374250822781208916457834869746698132157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082F01AtanShifted.lo) = q11EdgeS005G024082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G024082F01AtanValue_exact : atanI q11EdgeS005G024082F01AtanArgument = q11EdgeS005G024082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082F01AtanArgument q11EdgeS005G024082F01AtanMagnitude q11EdgeS005G024082F01AtanPositive q11EdgeS005G024082F01AtanValue
    q11EdgeS005G024082F01AtanMagnitude_exact q11EdgeS005G024082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F01AtanArgument = N3.frac (61732618174584088316869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28631571051950000000000 ≤ (61732618174584088316869 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G024082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F01AtanPositive.lo = N3.frac (3351612433314068442872431003659778603625148514203732219163145304761520700427375064312885899293276857290309632315244752316790707043186805414165210501323701496566855859413482151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_938a50e56148782c
  have hBridge10 : q11EdgeS005G024082F01AtanPositive.hi = N3.frac (16758062166583752702935845737736435611599996962961054327119406387214001359511687232320379311484945661674140062057839835406423713547820372374250822781208916457834869746698132157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ed603e17ada35c2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1249623547984 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3351612433314068442872431003659778603625148514203732219163145304761520700427375064312885899293276857290309632315244752316790707043186805414165210501323701496566855859413482151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1581199979479687923084716197114737133122366585059360860114677893209244720779276826139195608313822161320446542995888452048630895619910332791012228017409175994081172486331826176 rfl
  have hInt13 : (3351612433314068442872431003659778603625148514203732219163145304761520700427375064312885899293276857290309632315244752316790707043186805414165210501323701496566855859413482151 : Int) * 1099511627776 < ((1249623547984 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1367797619173946287610166400757246943109606234220836208730819300308562216401694480355142417862584893856787270734630415923572930802277817810731442487859662405918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G024082F01AtanPositive.lo) = N3.frac (1249623547984) 1099511627776 := root129_rdn_cert (1249623547984 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1249623547986 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16758062166583752702935845737736435611599996962961054327119406387214001359511687232320379311484945661674140062057839835406423713547820372374250822781208916457834869746698132157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7906000025060400018706148112423846916949849000689344149107747873315319055098751386248797235440210359011151337957216143291495235184792703120101851341160583805000089241839992831 rfl
  have hInt17 : (16758062166583752702935845737736435611599996962961054327119406387214001359511687232320379311484945661674140062057839835406423713547820372374250822781208916457834869746698132157 : Int) * 1099511627776 ≤ (1249623547986 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6838987968207771034768264876936073464210015095711641195119738094273715630806105146222892895441824916875017730695378196569523896926148049888616501185183608194999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G024082F01AtanPositive.hi) = N3.frac (1249623547986) 1099511627776 := root129_rup_cert (1249623547986 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G024082F01AtanValue.lo = N3.frac (78101471749) (68719476736) := by simp only [q11EdgeS005G024082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G024082F01AtanValue.hi = N3.frac (624811773993) (549755813888) := by simp only [q11EdgeS005G024082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1249623547984 : Int) * 68719476736 = (78101471749 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G024082F01AtanPositive.lo) = q11EdgeS005G024082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1249623547986 : Int) * 549755813888 = (624811773993 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G024082F01AtanPositive.hi) = q11EdgeS005G024082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G024082F01 : EV := ⟨⟨((146474145021 : Rat) / 549755813888), ((146474145023 : Rat) / 549755813888)⟩, ⟨((692026782001 : Rat) / 1099511627776), ((346013391001 : Rat) / 549755813888)⟩, ⟨((78101471749 : Rat) / 68719476736), ((624811773993 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G024082F01AtU_exact : edge q11EdgeS005G024082F01U q11EdgeS005G024082Y = q11EdgeS005G024082F01 := by
  refine q11Edge082_exact q11EdgeS005G024082F01U q11EdgeS005G024082Y q11EdgeS005G024082F01LogArgument q11EdgeS005G024082F01AtanArgument q11EdgeS005G024082F01LogValue q11EdgeS005G024082F01AtanValue q11EdgeS005G024082F01
    q11EdgeS005G024082F01LogArgument_exact q11EdgeS005G024082F01AtanArgument_exact q11EdgeS005G024082F01LogValue_exact q11EdgeS005G024082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F01U = N3.frac (61732618174584088316869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 36264348921754399405000 ≤ (61732618174584088316869 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G024082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082F01LogValue.lo = N3.frac (692026782001) (549755813888) := by simp only [q11EdgeS005G024082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082F01LogValue.hi = N3.frac (346013391001) (274877906944) := by simp only [q11EdgeS005G024082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (692026782001 : Int) * (1099511627776 : Int) = (692026782001 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.lo) = N3.frac (692026782001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (346013391001 : Int) * (549755813888 : Int) = (346013391001 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.hi) = N3.frac (346013391001) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082F01AtanValue.lo = N3.frac (78101471749) (68719476736) := by simp only [q11EdgeS005G024082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082F01AtanValue.hi = N3.frac (624811773993) (549755813888) := by simp only [q11EdgeS005G024082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((692026782001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-407484845775 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.lo) - (1 : Rat)) = N3.frac (-407484845775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (61732618174584088316869 : Int) * (-407484845775 : Int) * (1594922932527800405899231834931200 : Int) = (-1006204255846294370102733751835139 : Int) * 36264348921754399405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.lo) - (1 : Rat))) = N3.frac (-1006204255846294370102733751835139) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (3893854815741700209714921472 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (78101471749 : Int) * (3893854815741700209714921472 : Int) = (3494012246317748650563359375 : Int) * 7252869784350879881 * 68719476736 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082F01AtanValue.lo) = N3.frac (3494012246317748650563359375) (3893854815741700209714921472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (3893854815741700209714921472 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1594922932527800405899231834931200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-1006204255846294370102733751835139 : Int) * 3893854815741700209714921472 + (3494012246317748650563359375 : Int) * 1594922932527800405899231834931200) * (1594922932527800405899231834931200 : Int) = (424943160245455477168018248164861 : Int) * 1594922932527800405899231834931200 * 3893854815741700209714921472 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F01AtanValue.lo)) = N3.frac (424943160245455477168018248164861) (1594922932527800405899231834931200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((346013391001 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-203742422887 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.hi) - (1 : Rat)) = N3.frac (-203742422887) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (61732618174584088316869 : Int) * (-203742422887 : Int) * (19936536656597505073740397936640000 : Int) = (-12577553198047813317196879853780803 : Int) * 36264348921754399405000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.hi) - (1 : Rat))) = N3.frac (-12577553198047813317196879853780803) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (624811773993 : Int) * (31150838525933601677719371776 : Int) = (27952097970586726034275546875 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082F01AtanValue.hi) = N3.frac (27952097970586726034275546875) (31150838525933601677719371776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-12577553198047813317196879853780803 : Int) * 31150838525933601677719371776 + (27952097970586726034275546875 : Int) * 19936536656597505073740397936640000) * (19936536656597505073740397936640000 : Int) = (5311789503127691344739470146219197 : Int) * 19936536656597505073740397936640000 * 31150838525933601677719371776 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F01AtanValue.hi)) = N3.frac (5311789503127691344739470146219197) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1594922932527800405899231834931200 : Nat) := by decide +kernel
  have hInt79 : (292948290042 : Int) * 1594922932527800405899231834931200 ≤ (424943160245455477168018248164861 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (424943160245455477168018248164861 : Int) * 1099511627776 < ((292948290042 : Int)+1) * 1594922932527800405899231834931200 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F01AtanValue.lo))) = N3.frac (292948290042) 1099511627776 := root129_rdn_cert (292948290042 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (19936536656597505073740397936640000 : Nat) := by decide +kernel
  have hInt83 : ((292948290046 : Int)-1) * 19936536656597505073740397936640000 < (5311789503127691344739470146219197 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (5311789503127691344739470146219197 : Int) * 1099511627776 ≤ (292948290046 : Int) * 19936536656597505073740397936640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F01AtanValue.hi))) = N3.frac (292948290046) 1099511627776 := root129_rup_cert (292948290046 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082F01.g.lo = N3.frac (146474145021) (549755813888) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (292948290042 : Int) * 549755813888 = (146474145021 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F01AtanValue.lo))) = q11EdgeS005G024082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082F01.g.hi = N3.frac (146474145023) (549755813888) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (292948290046 : Int) * 549755813888 = (146474145023 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F01AtanValue.hi))) = q11EdgeS005G024082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082F01.l.lo = N3.frac (692026782001) (1099511627776) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (692026782001 : Int) * 1099511627776 = (692026782001 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.lo) = q11EdgeS005G024082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082F01.l.hi = N3.frac (346013391001) (549755813888) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (346013391001 : Int) * 549755813888 = (346013391001 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F01LogValue.hi) = q11EdgeS005G024082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082F01.a.lo = N3.frac (78101471749) (68719476736) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (78101471749 : Int) * 68719476736 = (78101471749 : Int) * 68719476736 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082F01AtanValue.lo = q11EdgeS005G024082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082F01.a.hi = N3.frac (624811773993) (549755813888) := by simp only [q11EdgeS005G024082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (624811773993 : Int) * 549755813888 = (624811773993 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082F01AtanValue.hi = q11EdgeS005G024082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082F01_exact : edge (q11EdgeS005G024082X + frequencyEdge 1) q11EdgeS005G024082Y = q11EdgeS005G024082F01 := by
  rw [q11EdgeS005G024082F01U_exact]
  exact q11EdgeS005G024082F01AtU_exact

end Li2Lean.P0.Q11Data
end
