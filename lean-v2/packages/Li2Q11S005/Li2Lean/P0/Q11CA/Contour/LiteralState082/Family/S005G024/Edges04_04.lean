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

def q11EdgeS005G024082P04U : Rat := ((-19862166899363310344381 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082P04LogArgument : Rat := ((1214272534841024767192391672095372240818273161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082P04AtanArgument : Rat := ((-19862166899363310344381 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082P04U_exact : q11EdgeS005G024082X - pinnedEdge 4 = q11EdgeS005G024082P04U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 32 - (24 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (-19862166899363310344381 : Int) * 36264348921754399405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X - pinnedEdge 4) = N3.frac (-19862166899363310344381) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082P04U = N3.frac (-19862166899363310344381) (36264348921754399405000) := by simp only [q11EdgeS005G024082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-19862166899363310344381 : Int) * 36264348921754399405000 = (-19862166899363310344381 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X - pinnedEdge 4) = q11EdgeS005G024082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082P04LogArgument_exact : q11EdgeS005G024082P04U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082P04LogArgument := by
  have hBridge1 : q11EdgeS005G024082P04U = N3.frac (-19862166899363310344381) (36264348921754399405000) := by simp only [q11EdgeS005G024082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-19862166899363310344381 : Int) * (-19862166899363310344381 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (394505673938163537593589172095372240818273161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P04U * q11EdgeS005G024082P04U) = N3.frac (394505673938163537593589172095372240818273161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04U ^ 2) = (q11EdgeS005G024082P04U * q11EdgeS005G024082P04U) := pow_two q11EdgeS005G024082P04U
  have hBridge8 : (q11EdgeS005G024082P04U ^ 2) = N3.frac (394505673938163537593589172095372240818273161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((394505673938163537593589172095372240818273161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (1214272534841024767192391672095372240818273161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082P04U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (1214272534841024767192391672095372240818273161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082P04LogArgument = N3.frac (1214272534841024767192391672095372240818273161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1214272534841024767192391672095372240818273161 : Int) * 1315103002718749470738998702472264354025000000 = (1214272534841024767192391672095372240818273161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082P04U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082P04AtanArgument_exact : q11EdgeS005G024082P04U / q11EdgeS005G024082Y = q11EdgeS005G024082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G024082P04U = N3.frac (-19862166899363310344381) (36264348921754399405000) := by simp only [q11EdgeS005G024082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-19862166899363310344381 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (-19862166899363310344381 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P04U / q11EdgeS005G024082Y) = N3.frac (-19862166899363310344381) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082P04AtanArgument = N3.frac (-19862166899363310344381) (28631571051950000000000) := by simp only [q11EdgeS005G024082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-19862166899363310344381 : Int) * 28631571051950000000000 = (-19862166899363310344381 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P04U / q11EdgeS005G024082Y) = q11EdgeS005G024082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082P04LogK : Int := 0
def q11EdgeS005G024082P04LogDown : Rat := ((31725337497 : Rat) / 34359738368)
def q11EdgeS005G024082P04LogUp : Rat := ((1015210799905 : Rat) / 1099511627776)
def q11EdgeS005G024082P04LogY : Rat := ((-2634400871 : Rat) / 66085075865)
theorem q11EdgeS005G024082P04LogK_exact : logRed q11EdgeS005G024082P04LogArgument = q11EdgeS005G024082P04LogK := by
  have hBridge1 : q11EdgeS005G024082P04LogArgument = N3.frac (1214272534841024767192391672095372240818273161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (308623167323894429898589254155363854178376441 : Int) * 1214272534841024767192391672095372240818273161 + (-284960672222871013755456669752057461507387289 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082P04LogArgument.num = (1214272534841024767192391672095372240818273161 : Int) ∧ q11EdgeS005G024082P04LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (308623167323894429898589254155363854178376441) (-284960672222871013755456669752057461507387289) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1214272534841024767192391672095372240818273161 := by decide +kernel
  have hInt6 : (1214272534841024767192391672095372240818273161 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1214272534841024767192391672095372240818273161 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1214272534841024767192391672095372240818273161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (1214272534841024767192391672095372240818273161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P04LogArgument / pow2z (0 : Int)) = N3.frac (1214272534841024767192391672095372240818273161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1214272534841024767192391672095372240818273161 : Int) * 3 ≤ (4 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082P04LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1315103002718749470738998702472264354025000000 ≤ (1214272534841024767192391672095372240818273161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082P04LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 149 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082P04LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1214272534841024767192391672095372240818273161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082P04LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G024082P04LogDown_exact : rdn (q11EdgeS005G024082P04LogArgument / pow2z q11EdgeS005G024082P04LogK) = q11EdgeS005G024082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P04LogArgument = N3.frac (1214272534841024767192391672095372240818273161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1214272534841024767192391672095372240818273161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (1214272534841024767192391672095372240818273161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P04LogArgument / pow2z q11EdgeS005G024082P04LogK) = N3.frac (1214272534841024767192391672095372240818273161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1315103002718749470738998702472264354025000000 : Nat) := by decide +kernel
  have hInt17 : (1015210799904 : Int) * 1315103002718749470738998702472264354025000000 ≤ (1214272534841024767192391672095372240818273161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1214272534841024767192391672095372240818273161 : Int) * 1099511627776 < ((1015210799904 : Int)+1) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082P04LogArgument / pow2z q11EdgeS005G024082P04LogK)) = N3.frac (1015210799904) 1099511627776 := root129_rdn_cert (1015210799904 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P04LogDown = N3.frac (31725337497) (34359738368) := by simp only [q11EdgeS005G024082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1015210799904 : Int) * 34359738368 = (31725337497 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082P04LogArgument / pow2z q11EdgeS005G024082P04LogK)) = q11EdgeS005G024082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P04LogUp_exact : rup (q11EdgeS005G024082P04LogArgument / pow2z q11EdgeS005G024082P04LogK) = q11EdgeS005G024082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P04LogArgument = N3.frac (1214272534841024767192391672095372240818273161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1214272534841024767192391672095372240818273161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (1214272534841024767192391672095372240818273161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P04LogArgument / pow2z q11EdgeS005G024082P04LogK) = N3.frac (1214272534841024767192391672095372240818273161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1315103002718749470738998702472264354025000000 : Nat) := by decide +kernel
  have hInt17 : ((1015210799905 : Int)-1) * 1315103002718749470738998702472264354025000000 < (1214272534841024767192391672095372240818273161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1214272534841024767192391672095372240818273161 : Int) * 1099511627776 ≤ (1015210799905 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082P04LogArgument / pow2z q11EdgeS005G024082P04LogK)) = N3.frac (1015210799905) 1099511627776 := root129_rup_cert (1015210799905 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P04LogUp = N3.frac (1015210799905) (1099511627776) := by simp only [q11EdgeS005G024082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1015210799905 : Int) * 1099511627776 = (1015210799905 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082P04LogArgument / pow2z q11EdgeS005G024082P04LogK)) = q11EdgeS005G024082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P04LogY_exact : logCoordinate q11EdgeS005G024082P04LogDown = q11EdgeS005G024082P04LogY := by
  have hBridge1 : q11EdgeS005G024082P04LogDown = N3.frac (31725337497) (34359738368) := by simp only [q11EdgeS005G024082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((31725337497 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-2634400871 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082P04LogDown - (1 : Rat)) = N3.frac (-2634400871) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((31725337497 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (66085075865 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P04LogDown + (1 : Rat)) = N3.frac (66085075865) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-2634400871 : Int) * 34359738368 * (66085075865 : Int) = (-2634400871 : Int) * 34359738368 * (66085075865 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082P04LogDown - (1 : Rat)) / (q11EdgeS005G024082P04LogDown + (1 : Rat))) = N3.frac (-2634400871) (66085075865) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082P04LogDown = ((q11EdgeS005G024082P04LogDown - (1 : Rat)) / (q11EdgeS005G024082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082P04LogDown = N3.frac (-2634400871) (66085075865) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-2634400871 : Int) * 66085075865 = (-2634400871 : Int) * 66085075865 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082P04LogDown = q11EdgeS005G024082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082P04LogH0 : Rat := ((1101532641391069681970268978060584022809655107985210106847414695201232226271904002662038215147930301559728524988 : Rat) / 1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125)
def q11EdgeS005G024082P04LogH1 : Rat := ((84111133144915878381327131683979277767336906760780492728515294206804656155466884742638343 : Rat) / 252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125)
def q11EdgeS005G024082P04LogH2 : Rat := ((11557845354277999307382624109093193754807864654692786093501973921248 : Rat) / 57723624384777362268729201041860319042082457871772221583946057453125)
def q11EdgeS005G024082P04LogH3 : Rat := ((1890540181840729695252741079775509856448466703 : Rat) / 13217423522673983393811586598613849301358383125)
def q11EdgeS005G024082P04LogH4 : Rat := ((48102070384452990508244 : Rat) / 432356487956197744324275)
def q11EdgeS005G024082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P04LogP1 : Rat := ((6940067949125558641 : Rat) / 4367237252082805498225)
def q11EdgeS005G024082P04LogP2 : Rat := ((48164543138479837601263959590329766881 : Rat) / 19072761215979774017044136505936290478150625)
def q11EdgeS005G024082P04LogP3 : Rat := ((334265202119639264100110451056794188119910519340425168721 : Rat) / 83295273282507016260792497895902336280061266770234085979720140625)
def q11EdgeS005G024082P04LogP4 : Rat := ((2319823215738485204734855094149840479845055656099463643323517423775804468161 : Rat) / 363770220401782267969448268511649400477727126222887991379238584761606775990520187890625)
def q11EdgeS005G024082P04LogP5 : Rat := ((16099730747184047385519444895773800488588832266033187065869523126574120722244258169493022929201 : Rat) / 1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625)
def q11EdgeS005G024082P04LogP6 : Rat := ((111733225348083289577423089804036822904963640081586312713262506695540680204394825055034865535884647896721316775841 : Rat) / 6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625)
theorem q11EdgeS005G024082P04LogH6_exact : hsum (q11EdgeS005G024082P04LogY ^ 2) 6 0 = q11EdgeS005G024082P04LogH6 := by
  have hBridge1 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge8 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082P04LogH5_exact : hsum (q11EdgeS005G024082P04LogY ^ 2) 5 1 = q11EdgeS005G024082P04LogH5 := by
  have hBridge1 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge8 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6940067949125558641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4367237252082805498225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH6)) = q11EdgeS005G024082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 5 0 q11EdgeS005G024082P04LogH6 q11EdgeS005G024082P04LogH5 q11EdgeS005G024082P04LogH6_exact hBridge32
theorem q11EdgeS005G024082P04LogH4_exact : hsum (q11EdgeS005G024082P04LogY ^ 2) 4 2 = q11EdgeS005G024082P04LogH4 := by
  have hBridge1 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge8 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P04LogH4 = N3.frac (48102070384452990508244) (432356487956197744324275) := by simp only [q11EdgeS005G024082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48039609772910860480475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6940067949125558641 : Int) * (1 : Int) * (48039609772910860480475 : Int) = (6940067949125558641 : Int) * 4367237252082805498225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH5) = N3.frac (6940067949125558641) (48039609772910860480475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48039609772910860480475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (432356487956197744324275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48039609772910860480475 + (6940067949125558641 : Int) * 9) * (432356487956197744324275 : Int) = (48102070384452990508244 : Int) * 9 * 48039609772910860480475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH5)) = N3.frac (48102070384452990508244) (432356487956197744324275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432356487956197744324275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (432356487956197744324275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48102070384452990508244 : Int) * 432356487956197744324275 = (48102070384452990508244 : Int) * 432356487956197744324275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH5)) = q11EdgeS005G024082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 4 1 q11EdgeS005G024082P04LogH5 q11EdgeS005G024082P04LogH4 q11EdgeS005G024082P04LogH5_exact hBridge32
theorem q11EdgeS005G024082P04LogH3_exact : hsum (q11EdgeS005G024082P04LogY ^ 2) 3 3 = q11EdgeS005G024082P04LogH3 := by
  have hBridge1 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge8 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P04LogH3 = N3.frac (1890540181840729695252741079775509856448466703) (13217423522673983393811586598613849301358383125) := by simp only [q11EdgeS005G024082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P04LogH4 = N3.frac (48102070384452990508244) (432356487956197744324275) := by simp only [q11EdgeS005G024082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (432356487956197744324275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1888203360381997627687369514087692757336911875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6940067949125558641 : Int) * (48102070384452990508244 : Int) * (1888203360381997627687369514087692757336911875 : Int) = (333831636961723937910223669688157015936404 : Int) * 4367237252082805498225 * 432356487956197744324275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH4) = N3.frac (333831636961723937910223669688157015936404) (1888203360381997627687369514087692757336911875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1888203360381997627687369514087692757336911875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (13217423522673983393811586598613849301358383125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1888203360381997627687369514087692757336911875 + (333831636961723937910223669688157015936404 : Int) * 7) * (13217423522673983393811586598613849301358383125 : Int) = (1890540181840729695252741079775509856448466703 : Int) * 7 * 1888203360381997627687369514087692757336911875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH4)) = N3.frac (1890540181840729695252741079775509856448466703) (13217423522673983393811586598613849301358383125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13217423522673983393811586598613849301358383125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (13217423522673983393811586598613849301358383125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1890540181840729695252741079775509856448466703 : Int) * 13217423522673983393811586598613849301358383125 = (1890540181840729695252741079775509856448466703 : Int) * 13217423522673983393811586598613849301358383125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH4)) = q11EdgeS005G024082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 3 2 q11EdgeS005G024082P04LogH4 q11EdgeS005G024082P04LogH3 q11EdgeS005G024082P04LogH4_exact hBridge32
theorem q11EdgeS005G024082P04LogH2_exact : hsum (q11EdgeS005G024082P04LogY ^ 2) 2 4 = q11EdgeS005G024082P04LogH2 := by
  have hBridge1 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge8 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P04LogH2 = N3.frac (11557845354277999307382624109093193754807864654692786093501973921248) (57723624384777362268729201041860319042082457871772221583946057453125) := by simp only [q11EdgeS005G024082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P04LogH3 = N3.frac (1890540181840729695252741079775509856448466703) (13217423522673983393811586598613849301358383125) := by simp only [q11EdgeS005G024082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (13217423522673983393811586598613849301358383125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (57723624384777362268729201041860319042082457871772221583946057453125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6940067949125558641 : Int) * (1890540181840729695252741079775509856448466703 : Int) * (57723624384777362268729201041860319042082457871772221583946057453125 : Int) = (13120477322526853636783900721129946391373080338341776712762430623 : Int) * 4367237252082805498225 * 13217423522673983393811586598613849301358383125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH3) = N3.frac (13120477322526853636783900721129946391373080338341776712762430623) (57723624384777362268729201041860319042082457871772221583946057453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (57723624384777362268729201041860319042082457871772221583946057453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (57723624384777362268729201041860319042082457871772221583946057453125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 57723624384777362268729201041860319042082457871772221583946057453125 + (13120477322526853636783900721129946391373080338341776712762430623 : Int) * 5) * (57723624384777362268729201041860319042082457871772221583946057453125 : Int) = (11557845354277999307382624109093193754807864654692786093501973921248 : Int) * 5 * 57723624384777362268729201041860319042082457871772221583946057453125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH3)) = N3.frac (11557845354277999307382624109093193754807864654692786093501973921248) (57723624384777362268729201041860319042082457871772221583946057453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57723624384777362268729201041860319042082457871772221583946057453125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57723624384777362268729201041860319042082457871772221583946057453125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11557845354277999307382624109093193754807864654692786093501973921248 : Int) * 57723624384777362268729201041860319042082457871772221583946057453125 = (11557845354277999307382624109093193754807864654692786093501973921248 : Int) * 57723624384777362268729201041860319042082457871772221583946057453125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH3)) = q11EdgeS005G024082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 2 3 q11EdgeS005G024082P04LogH3 q11EdgeS005G024082P04LogH2 q11EdgeS005G024082P04LogH3_exact hBridge32
theorem q11EdgeS005G024082P04LogH1_exact : hsum (q11EdgeS005G024082P04LogY ^ 2) 1 5 = q11EdgeS005G024082P04LogH1 := by
  have hBridge1 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge8 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P04LogH1 = N3.frac (84111133144915878381327131683979277767336906760780492728515294206804656155466884742638343) (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125) := by simp only [q11EdgeS005G024082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P04LogH2 = N3.frac (11557845354277999307382624109093193754807864654692786093501973921248) (57723624384777362268729201041860319042082457871772221583946057453125) := by simp only [q11EdgeS005G024082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57723624384777362268729201041860319042082457871772221583946057453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6940067949125558641 : Int) * (11557845354277999307382624109093193754807864654692786093501973921248 : Int) * (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 : Int) = (80212232104174480384581657788266256981940603293366719911181126873490901656721339903968 : Int) * 4367237252082805498225 * 57723624384777362268729201041860319042082457871772221583946057453125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH2) = N3.frac (80212232104174480384581657788266256981940603293366719911181126873490901656721339903968) (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 + (80212232104174480384581657788266256981940603293366719911181126873490901656721339903968 : Int) * 3) * (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 : Int) = (84111133144915878381327131683979277767336906760780492728515294206804656155466884742638343 : Int) * 3 * 252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH2)) = N3.frac (84111133144915878381327131683979277767336906760780492728515294206804656155466884742638343) (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (84111133144915878381327131683979277767336906760780492728515294206804656155466884742638343 : Int) * 252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 = (84111133144915878381327131683979277767336906760780492728515294206804656155466884742638343 : Int) * 252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH2)) = q11EdgeS005G024082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 1 4 q11EdgeS005G024082P04LogH2 q11EdgeS005G024082P04LogH1 q11EdgeS005G024082P04LogH2_exact hBridge32
theorem q11EdgeS005G024082P04LogH0_exact : hsum (q11EdgeS005G024082P04LogY ^ 2) 0 6 = q11EdgeS005G024082P04LogH0 := by
  have hBridge1 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge8 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P04LogH0 = N3.frac (1101532641391069681970268978060584022809655107985210106847414695201232226271904002662038215147930301559728524988) (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125) := by simp only [q11EdgeS005G024082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P04LogH1 = N3.frac (84111133144915878381327131683979277767336906760780492728515294206804656155466884742638343) (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125) := by simp only [q11EdgeS005G024082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6940067949125558641 : Int) * (84111133144915878381327131683979277767336906760780492728515294206804656155466884742638343 : Int) * (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 : Int) = (583736979303663139426076120432967696843931625283922444011623862447253134176842853512614184721557812101571863 : Int) * 4367237252082805498225 * 252092762738435111702827650078573034531064898472461378025812339239793495761430490208203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH1) = N3.frac (583736979303663139426076120432967696843931625283922444011623862447253134176842853512614184721557812101571863) (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 + (583736979303663139426076120432967696843931625283922444011623862447253134176842853512614184721557812101571863 : Int) * 1) * (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 : Int) = (1101532641391069681970268978060584022809655107985210106847414695201232226271904002662038215147930301559728524988 : Int) * 1 * 1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH1)) = N3.frac (1101532641391069681970268978060584022809655107985210106847414695201232226271904002662038215147930301559728524988) (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1101532641391069681970268978060584022809655107985210106847414695201232226271904002662038215147930301559728524988 : Int) * 1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 = (1101532641391069681970268978060584022809655107985210106847414695201232226271904002662038215147930301559728524988 : Int) * 1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P04LogY ^ 2) * q11EdgeS005G024082P04LogH1)) = q11EdgeS005G024082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 0 5 q11EdgeS005G024082P04LogH1 q11EdgeS005G024082P04LogH0 q11EdgeS005G024082P04LogH1_exact hBridge32
theorem q11EdgeS005G024082P04LogP0_exact : (q11EdgeS005G024082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P04LogP0 := by
  have hBridge1 : q11EdgeS005G024082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082P04LogP1_exact : (q11EdgeS005G024082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P04LogP1 := by
  have hBridge1 : q11EdgeS005G024082P04LogP1 = N3.frac (6940067949125558641) (4367237252082805498225) := by simp only [q11EdgeS005G024082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge10 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6940067949125558641 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 1 * 4367237252082805498225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P04LogP0 * (q11EdgeS005G024082P04LogY ^ 2)) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6940067949125558641 : Int) * 4367237252082805498225 = (6940067949125558641 : Int) * 4367237252082805498225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P04LogP0 * (q11EdgeS005G024082P04LogY ^ 2)) = q11EdgeS005G024082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 0 q11EdgeS005G024082P04LogP0 q11EdgeS005G024082P04LogP1 q11EdgeS005G024082P04LogP0_exact hBridge19
theorem q11EdgeS005G024082P04LogP2_exact : (q11EdgeS005G024082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P04LogP2 := by
  have hBridge1 : q11EdgeS005G024082P04LogP2 = N3.frac (48164543138479837601263959590329766881) (19072761215979774017044136505936290478150625) := by simp only [q11EdgeS005G024082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P04LogP1 = N3.frac (6940067949125558641) (4367237252082805498225) := by simp only [q11EdgeS005G024082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge10 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge9.trans hBridge8
  have hInt11 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19072761215979774017044136505936290478150625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6940067949125558641 : Int) * (6940067949125558641 : Int) * (19072761215979774017044136505936290478150625 : Int) = (48164543138479837601263959590329766881 : Int) * 4367237252082805498225 * 4367237252082805498225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P04LogP1 * (q11EdgeS005G024082P04LogY ^ 2)) = N3.frac (48164543138479837601263959590329766881) (19072761215979774017044136505936290478150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19072761215979774017044136505936290478150625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19072761215979774017044136505936290478150625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (48164543138479837601263959590329766881 : Int) * 19072761215979774017044136505936290478150625 = (48164543138479837601263959590329766881 : Int) * 19072761215979774017044136505936290478150625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P04LogP1 * (q11EdgeS005G024082P04LogY ^ 2)) = q11EdgeS005G024082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 1 q11EdgeS005G024082P04LogP1 q11EdgeS005G024082P04LogP2 q11EdgeS005G024082P04LogP1_exact hBridge19
theorem q11EdgeS005G024082P04LogP3_exact : (q11EdgeS005G024082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P04LogP3 := by
  have hBridge1 : q11EdgeS005G024082P04LogP3 = N3.frac (334265202119639264100110451056794188119910519340425168721) (83295273282507016260792497895902336280061266770234085979720140625) := by simp only [q11EdgeS005G024082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P04LogP2 = N3.frac (48164543138479837601263959590329766881) (19072761215979774017044136505936290478150625) := by simp only [q11EdgeS005G024082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge10 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge9.trans hBridge8
  have hInt11 : (19072761215979774017044136505936290478150625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83295273282507016260792497895902336280061266770234085979720140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (48164543138479837601263959590329766881 : Int) * (6940067949125558641 : Int) * (83295273282507016260792497895902336280061266770234085979720140625 : Int) = (334265202119639264100110451056794188119910519340425168721 : Int) * 19072761215979774017044136505936290478150625 * 4367237252082805498225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P04LogP2 * (q11EdgeS005G024082P04LogY ^ 2)) = N3.frac (334265202119639264100110451056794188119910519340425168721) (83295273282507016260792497895902336280061266770234085979720140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83295273282507016260792497895902336280061266770234085979720140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (83295273282507016260792497895902336280061266770234085979720140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (334265202119639264100110451056794188119910519340425168721 : Int) * 83295273282507016260792497895902336280061266770234085979720140625 = (334265202119639264100110451056794188119910519340425168721 : Int) * 83295273282507016260792497895902336280061266770234085979720140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P04LogP2 * (q11EdgeS005G024082P04LogY ^ 2)) = q11EdgeS005G024082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 2 q11EdgeS005G024082P04LogP2 q11EdgeS005G024082P04LogP3 q11EdgeS005G024082P04LogP2_exact hBridge19
theorem q11EdgeS005G024082P04LogP4_exact : (q11EdgeS005G024082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P04LogP4 := by
  have hBridge1 : q11EdgeS005G024082P04LogP4 = N3.frac (2319823215738485204734855094149840479845055656099463643323517423775804468161) (363770220401782267969448268511649400477727126222887991379238584761606775990520187890625) := by simp only [q11EdgeS005G024082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P04LogP3 = N3.frac (334265202119639264100110451056794188119910519340425168721) (83295273282507016260792497895902336280061266770234085979720140625) := by simp only [q11EdgeS005G024082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge10 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge9.trans hBridge8
  have hInt11 : (83295273282507016260792497895902336280061266770234085979720140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (363770220401782267969448268511649400477727126222887991379238584761606775990520187890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (334265202119639264100110451056794188119910519340425168721 : Int) * (6940067949125558641 : Int) * (363770220401782267969448268511649400477727126222887991379238584761606775990520187890625 : Int) = (2319823215738485204734855094149840479845055656099463643323517423775804468161 : Int) * 83295273282507016260792497895902336280061266770234085979720140625 * 4367237252082805498225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P04LogP3 * (q11EdgeS005G024082P04LogY ^ 2)) = N3.frac (2319823215738485204734855094149840479845055656099463643323517423775804468161) (363770220401782267969448268511649400477727126222887991379238584761606775990520187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (363770220401782267969448268511649400477727126222887991379238584761606775990520187890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (363770220401782267969448268511649400477727126222887991379238584761606775990520187890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2319823215738485204734855094149840479845055656099463643323517423775804468161 : Int) * 363770220401782267969448268511649400477727126222887991379238584761606775990520187890625 = (2319823215738485204734855094149840479845055656099463643323517423775804468161 : Int) * 363770220401782267969448268511649400477727126222887991379238584761606775990520187890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P04LogP3 * (q11EdgeS005G024082P04LogY ^ 2)) = q11EdgeS005G024082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 3 q11EdgeS005G024082P04LogP3 q11EdgeS005G024082P04LogP4 q11EdgeS005G024082P04LogP3_exact hBridge19
theorem q11EdgeS005G024082P04LogP5_exact : (q11EdgeS005G024082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P04LogP5 := by
  have hBridge1 : q11EdgeS005G024082P04LogP5 = N3.frac (16099730747184047385519444895773800488588832266033187065869523126574120722244258169493022929201) (1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625) := by simp only [q11EdgeS005G024082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P04LogP4 = N3.frac (2319823215738485204734855094149840479845055656099463643323517423775804468161) (363770220401782267969448268511649400477727126222887991379238584761606775990520187890625) := by simp only [q11EdgeS005G024082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge10 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge9.trans hBridge8
  have hInt11 : (363770220401782267969448268511649400477727126222887991379238584761606775990520187890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2319823215738485204734855094149840479845055656099463643323517423775804468161 : Int) * (6940067949125558641 : Int) * (1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625 : Int) = (16099730747184047385519444895773800488588832266033187065869523126574120722244258169493022929201 : Int) * 363770220401782267969448268511649400477727126222887991379238584761606775990520187890625 * 4367237252082805498225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P04LogP4 * (q11EdgeS005G024082P04LogY ^ 2)) = N3.frac (16099730747184047385519444895773800488588832266033187065869523126574120722244258169493022929201) (1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16099730747184047385519444895773800488588832266033187065869523126574120722244258169493022929201 : Int) * 1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625 = (16099730747184047385519444895773800488588832266033187065869523126574120722244258169493022929201 : Int) * 1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P04LogP4 * (q11EdgeS005G024082P04LogY ^ 2)) = q11EdgeS005G024082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 4 q11EdgeS005G024082P04LogP4 q11EdgeS005G024082P04LogP5 q11EdgeS005G024082P04LogP4_exact hBridge19
theorem q11EdgeS005G024082P04LogP6_exact : (q11EdgeS005G024082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P04LogP6 := by
  have hBridge1 : q11EdgeS005G024082P04LogP6 = N3.frac (111733225348083289577423089804036822904963640081586312713262506695540680204394825055034865535884647896721316775841) (6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625) := by simp only [q11EdgeS005G024082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P04LogP5 = N3.frac (16099730747184047385519444895773800488588832266033187065869523126574120722244258169493022929201) (1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625) := by simp only [q11EdgeS005G024082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge10 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge9.trans hBridge8
  have hInt11 : (1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16099730747184047385519444895773800488588832266033187065869523126574120722244258169493022929201 : Int) * (6940067949125558641 : Int) * (6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625 : Int) = (111733225348083289577423089804036822904963640081586312713262506695540680204394825055034865535884647896721316775841 : Int) * 1588670857737036102209008516508154480682267209754583238677349309291176007413747705351407793597703814931640625 * 4367237252082805498225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P04LogP5 * (q11EdgeS005G024082P04LogY ^ 2)) = N3.frac (111733225348083289577423089804036822904963640081586312713262506695540680204394825055034865535884647896721316775841) (6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (111733225348083289577423089804036822904963640081586312713262506695540680204394825055034865535884647896721316775841 : Int) * 6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625 = (111733225348083289577423089804036822904963640081586312713262506695540680204394825055034865535884647896721316775841 : Int) * 6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P04LogP5 * (q11EdgeS005G024082P04LogY ^ 2)) = q11EdgeS005G024082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04LogY ^ 2) 5 q11EdgeS005G024082P04LogP5 q11EdgeS005G024082P04LogP6 q11EdgeS005G024082P04LogP5_exact hBridge19
def q11EdgeS005G024082P04LogPositive : QI := ⟨((-43853928313 : Rat) / 549755813888), ((-5481741039 : Rat) / 68719476736)⟩
theorem q11EdgeS005G024082P04LogPositive_exact : logPos q11EdgeS005G024082P04LogArgument q11EdgeS005G024082P04LogK = q11EdgeS005G024082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082P04LogArgument q11EdgeS005G024082P04LogK q11EdgeS005G024082P04LogDown q11EdgeS005G024082P04LogUp q11EdgeS005G024082P04LogY q11EdgeS005G024082P04LogH0 q11EdgeS005G024082P04LogP6 q11EdgeS005G024082P04LogPositive
    q11EdgeS005G024082P04LogDown_exact q11EdgeS005G024082P04LogUp_exact q11EdgeS005G024082P04LogY_exact q11EdgeS005G024082P04LogH0_exact q11EdgeS005G024082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P04LogDown = N3.frac (31725337497) (34359738368) := by simp only [q11EdgeS005G024082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P04LogUp = N3.frac (1015210799905) (1099511627776) := by simp only [q11EdgeS005G024082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P04LogY = N3.frac (-2634400871) (66085075865) := by simp only [q11EdgeS005G024082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082P04LogH0 = N3.frac (1101532641391069681970268978060584022809655107985210106847414695201232226271904002662038215147930301559728524988) (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125) := by simp only [q11EdgeS005G024082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P04LogP6 = N3.frac (111733225348083289577423089804036822904963640081586312713262506695540680204394825055034865535884647896721316775841) (6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625) := by simp only [q11EdgeS005G024082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 34359738368 < (31725337497 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (66085075865 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-2634400871 : Int) * 1 < (0 : Int) * 66085075865 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G024082P04LogY) = N3.frac (2634400871) (66085075865) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-2634400871) (66085075865))
  have hInt18 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-2634400871 : Int) * (1101532641391069681970268978060584022809655107985210106847414695201232226271904002662038215147930301559728524988 : Int) * (72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125 : Int) = (-2901878549915564621804169591907082440458439283685836560596832337136325697163972987441259792620992980276241484751932464548 : Int) * 66085075865 * 1100948904411766018830842901940151055112811176359926184403403071338784973137727159808525600963208743747626953125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0) = N3.frac (-2901878549915564621804169591907082440458439283685836560596832337136325697163972987441259792620992980276241484751932464548) (72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-2901878549915564621804169591907082440458439283685836560596832337136325697163972987441259792620992980276241484751932464548 : Int) * (72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125 : Int) = (-5803757099831129243608339183814164880916878567371673121193664674272651394327945974882519585241985960552482969503864929096 : Int) * 1 * 72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0)) = N3.frac (-5803757099831129243608339183814164880916878567371673121193664674272651394327945974882519585241985960552482969503864929096) (72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (458505033455699480225038298509640081773045560822996173364583508399443810006743360719556192808461861369546239580773613176088396695963134765625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2634400871 : Int) * (111733225348083289577423089804036822904963640081586312713262506695540680204394825055034865535884647896721316775841 : Int) * (458505033455699480225038298509640081773045560822996173364583508399443810006743360719556192808461861369546239580773613176088396695963134765625 : Int) = (294350106176629896243308609715265825576908963654261493273497120890375699746390185152876472703102398174650954958542442157511 : Int) * 66085075865 * 6938102551207527167526514853757898183099037603306474971912835957208805574044162606630249539299093023285980600587960196269775390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) = N3.frac (294350106176629896243308609715265825576908963654261493273497120890375699746390185152876472703102398174650954958542442157511) (458505033455699480225038298509640081773045560822996173364583508399443810006743360719556192808461861369546239580773613176088396695963134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (66085075865 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-2634400871 : Int) * (-2634400871 : Int) * (4367237252082805498225 : Int) = (6940067949125558641 : Int) * 66085075865 * 66085075865 := by decide +kernel
  have hBridge37 : (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) = N3.frac (6940067949125558641) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G024082P04LogY ^ 2) = (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogY) := pow_two q11EdgeS005G024082P04LogY
  have hBridge39 : (q11EdgeS005G024082P04LogY ^ 2) = N3.frac (6940067949125558641) (4367237252082805498225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4367237252082805498225 - (6940067949125558641 : Int) * 1) * (4367237252082805498225 : Int) = (4360297184133679939584 : Int) * 1 * 4367237252082805498225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2)) = N3.frac (4360297184133679939584) (4367237252082805498225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (458505033455699480225038298509640081773045560822996173364583508399443810006743360719556192808461861369546239580773613176088396695963134765625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4367237252082805498225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (457776413528838151966951327644900456041776301277562808555558755891470072570250224736410732593252752853267141036082661383504239001600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4360297184133679939584 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (294350106176629896243308609715265825576908963654261493273497120890375699746390185152876472703102398174650954958542442157511 : Int) * 4367237252082805498225 * (457776413528838151966951327644900456041776301277562808555558755891470072570250224736410732593252752853267141036082661383504239001600000000000 : Int) = (294350106176629896243308609715265825576908963654261493273497120890375699746390185152876472703102398174650954958542442157511 : Int) * 458505033455699480225038298509640081773045560822996173364583508399443810006743360719556192808461861369546239580773613176088396695963134765625 * (4360297184133679939584 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2))) = N3.frac (294350106176629896243308609715265825576908963654261493273497120890375699746390185152876472703102398174650954958542442157511) (457776413528838151966951327644900456041776301277562808555558755891470072570250224736410732593252752853267141036082661383504239001600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (457776413528838151966951327644900456041776301277562808555558755891470072570250224736410732593252752853267141036082661383504239001600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (228888206764419075983475663822450228020888150638781404277779377945735036285125112368205366296626376426633570518041330691752119500800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (294350106176629896243308609715265825576908963654261493273497120890375699746390185152876472703102398174650954958542442157511 : Int) * (228888206764419075983475663822450228020888150638781404277779377945735036285125112368205366296626376426633570518041330691752119500800000000000 : Int) = (294350106176629896243308609715265825576908963654261493273497120890375699746390185152876472703102398174650954958542442157511 : Int) * 1 * 457776413528838151966951327644900456041776301277562808555558755891470072570250224736410732593252752853267141036082661383504239001600000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2)))) = N3.frac (294350106176629896243308609715265825576908963654261493273497120890375699746390185152876472703102398174650954958542442157511) (228888206764419075983475663822450228020888150638781404277779377945735036285125112368205366296626376426633570518041330691752119500800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G024082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G024082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G024082P04LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G024082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1015210799905 : Int) * 34359738368 - (31725337497 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge71 : (q11EdgeS005G024082P04LogUp - q11EdgeS005G024082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1015210799904 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (31725337497 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 34359738368 * (1015210799904 : Int) = (1 : Int) * 1099511627776 * (31725337497 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P04LogUp - q11EdgeS005G024082P04LogDown) / q11EdgeS005G024082P04LogDown) = N3.frac (1) (1015210799904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (228888206764419075983475663822450228020888150638781404277779377945735036285125112368205366296626376426633570518041330691752119500800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-5803757099831129243608339183814164880916878567371673121193664674272651394327945974882519585241985960552482969503864929096 : Int) * 228888206764419075983475663822450228020888150638781404277779377945735036285125112368205366296626376426633570518041330691752119500800000000000 - (294350106176629896243308609715265825576908963654261493273497120890375699746390185152876472703102398174650954958542442157511 : Int) * 72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125) * (1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000 : Int) = (-120505265427569171537525594841899314776429292631921322489129334091390069540900709706582656690749462685257919827916267276877798173237497876411 : Int) * 72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125 * 228888206764419075983475663822450228020888150638781404277779377945735036285125112368205366296626376426633570518041330691752119500800000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2))))) = N3.frac (-120505265427569171537525594841899314776429292631921322489129334091390069540900709706582656690749462685257919827916267276877798173237497876411) (1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G024082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-120505265427569171537525594841899314776429292631921322489129334091390069540900709706582656690749462685257919827916267276877798173237497876411 : Int) * 1 + (0 : Int) * 1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000) * (1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000 : Int) = (-120505265427569171537525594841899314776429292631921322489129334091390069540900709706582656690749462685257919827916267276877798173237497876411 : Int) * 1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2))))) + ((q11EdgeS005G024082P04LogK : Rat) * L2.lo)) = N3.frac (-120505265427569171537525594841899314776429292631921322489129334091390069540900709706582656690749462685257919827916267276877798173237497876411) (1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (228888206764419075983475663822450228020888150638781404277779377945735036285125112368205366296626376426633570518041330691752119500800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (7553310823225829507454696906140857524689308971079786341166719472209256197409128708150777087788670422078907827095363912827819943526400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-5803757099831129243608339183814164880916878567371673121193664674272651394327945974882519585241985960552482969503864929096 : Int) * 228888206764419075983475663822450228020888150638781404277779377945735036285125112368205366296626376426633570518041330691752119500800000000000 + (294350106176629896243308609715265825576908963654261493273497120890375699746390185152876472703102398174650954958542442157511 : Int) * 72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125) * (7553310823225829507454696906140857524689308971079786341166719472209256197409128708150777087788670422078907827095363912827819943526400000000000 : Int) = (-602526327137845838260520966551923421823778221952062124369655069275691791653693569768117100191995093336442400734823056857425963602386306986329 : Int) * 72756291871540190553065271776611638166689922723165616442098871733597612066728686449617393213448366904393271610984423828125 * 228888206764419075983475663822450228020888150638781404277779377945735036285125112368205366296626376426633570518041330691752119500800000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2))))) = N3.frac (-602526327137845838260520966551923421823778221952062124369655069275691791653693569768117100191995093336442400734823056857425963602386306986329) (7553310823225829507454696906140857524689308971079786341166719472209256197409128708150777087788670422078907827095363912827819943526400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7553310823225829507454696906140857524689308971079786341166719472209256197409128708150777087788670422078907827095363912827819943526400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1015210799904 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-602526327137845838260520966551923421823778221952062124369655069275691791653693569768117100191995093336442400734823056857425963602386306986329 : Int) * 1015210799904 + (1 : Int) * 7553310823225829507454696906140857524689308971079786341166719472209256197409128708150777087788670422078907827095363912827819943526400000000000) * (1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000 : Int) = (-86075189590057956846174778379611429325730566389005750370261052127103948019594657693913685476386560763830094379672076624898867811540900998047 : Int) * 7553310823225829507454696906140857524689308971079786341166719472209256197409128708150777087788670422078907827095363912827819943526400000000000 * 1015210799904 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2))))) + ((q11EdgeS005G024082P04LogUp - q11EdgeS005G024082P04LogDown) / q11EdgeS005G024082P04LogDown)) = N3.frac (-86075189590057956846174778379611429325730566389005750370261052127103948019594657693913685476386560763830094379672076624898867811540900998047) (1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G024082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-86075189590057956846174778379611429325730566389005750370261052127103948019594657693913685476386560763830094379672076624898867811540900998047 : Int) * 1 + (0 : Int) * 1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000) * (1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000 : Int) = (-86075189590057956846174778379611429325730566389005750370261052127103948019594657693913685476386560763830094379672076624898867811540900998047 : Int) * 1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2))))) + ((q11EdgeS005G024082P04LogUp - q11EdgeS005G024082P04LogDown) / q11EdgeS005G024082P04LogDown)) + ((q11EdgeS005G024082P04LogK : Rat) * L2.hi)) = N3.frac (-86075189590057956846174778379611429325730566389005750370261052127103948019594657693913685476386560763830094379672076624898867811540900998047) (1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000 : Nat) := by decide +kernel
  have hInt114 : (-87707856626 : Int) * 1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000 ≤ (-120505265427569171537525594841899314776429292631921322489129334091390069540900709706582656690749462685257919827916267276877798173237497876411 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-120505265427569171537525594841899314776429292631921322489129334091390069540900709706582656690749462685257919827916267276877798173237497876411 : Int) * 1099511627776 < ((-87707856626 : Int)+1) * 1510662164645165901490939381228171504937861794215957268233343894441851239481825741630155417557734084415781565419072782565563988705280000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2))))) + ((q11EdgeS005G024082P04LogK : Rat) * L2.lo))) = N3.frac (-87707856626) 1099511627776 := root129_rdn_cert (-87707856626 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000 : Nat) := by decide +kernel
  have hInt118 : ((-87707856624 : Int)-1) * 1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000 < (-86075189590057956846174778379611429325730566389005750370261052127103948019594657693913685476386560763830094379672076624898867811540900998047 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-86075189590057956846174778379611429325730566389005750370261052127103948019594657693913685476386560763830094379672076624898867811540900998047 : Int) * 1099511627776 ≤ (-87707856624 : Int) * 1079044403317975643922099558020122503527044138725683763023817067458465171058446958307253869684095774582701118156480558975402849075200000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2))))) + ((q11EdgeS005G024082P04LogUp - q11EdgeS005G024082P04LogDown) / q11EdgeS005G024082P04LogDown)) + ((q11EdgeS005G024082P04LogK : Rat) * L2.hi))) = N3.frac (-87707856624) 1099511627776 := root129_rup_cert (-87707856624 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G024082P04LogPositive.lo = N3.frac (-43853928313) (549755813888) := by simp only [q11EdgeS005G024082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G024082P04LogPositive.hi = N3.frac (-5481741039) (68719476736) := by simp only [q11EdgeS005G024082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-87707856626 : Int) * 549755813888 = (-43853928313 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2))))) + ((q11EdgeS005G024082P04LogK : Rat) * L2.lo))) = q11EdgeS005G024082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-87707856624 : Int) * 68719476736 = (-5481741039 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G024082P04LogY * q11EdgeS005G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P04LogY) * q11EdgeS005G024082P04LogP6) / ((1 : Rat) - (q11EdgeS005G024082P04LogY ^ 2))))) + ((q11EdgeS005G024082P04LogUp - q11EdgeS005G024082P04LogDown) / q11EdgeS005G024082P04LogDown)) + ((q11EdgeS005G024082P04LogK : Rat) * L2.hi))) = q11EdgeS005G024082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G024082P04LogValue : QI := ⟨((-43853928313 : Rat) / 549755813888), ((-5481741039 : Rat) / 68719476736)⟩
theorem q11EdgeS005G024082P04LogValue_exact : logI q11EdgeS005G024082P04LogArgument = q11EdgeS005G024082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082P04LogArgument q11EdgeS005G024082P04LogK q11EdgeS005G024082P04LogPositive q11EdgeS005G024082P04LogValue q11EdgeS005G024082P04LogK_exact q11EdgeS005G024082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P04LogArgument = N3.frac (1214272534841024767192391672095372240818273161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (1214272534841024767192391672095372240818273161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P04LogPositive.lo = N3.frac (-43853928313) (549755813888) := by simp only [q11EdgeS005G024082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082P04LogPositive.hi = N3.frac (-5481741039) (68719476736) := by simp only [q11EdgeS005G024082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082P04LogValue.lo = N3.frac (-43853928313) (549755813888) := by simp only [q11EdgeS005G024082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082P04LogValue.hi = N3.frac (-5481741039) (68719476736) := by simp only [q11EdgeS005G024082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-43853928313 : Int) * 549755813888 = (-43853928313 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P04LogPositive.lo = q11EdgeS005G024082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-5481741039 : Int) * 68719476736 = (-5481741039 : Int) * 68719476736 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082P04LogPositive.hi = q11EdgeS005G024082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082P04AtanMagnitude : Rat := ((19862166899363310344381 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082P04AtanReduced : Rat := ((19862166899363310344381 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082P04AtanRatio : Rat := ((-6446045558396758622476 : Rat) / 174112784905889931033143)
def q11EdgeS005G024082P04AtanDown : Rat := ((-5088298117 : Rat) / 137438953472)
def q11EdgeS005G024082P04AtanUp : Rat := ((-40706384935 : Rat) / 1099511627776)
def q11EdgeS005G024082P04AtanIndex : Nat := 3
theorem q11EdgeS005G024082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082P04AtanArgument = q11EdgeS005G024082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082P04AtanArgument = N3.frac (-19862166899363310344381) (28631571051950000000000) := by simp only [q11EdgeS005G024082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-19862166899363310344381 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P04AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G024082P04AtanArgument) = N3.frac (19862166899363310344381) (28631571051950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-19862166899363310344381) (28631571051950000000000))
  have hBridge8 : q11EdgeS005G024082P04AtanMagnitude = N3.frac (19862166899363310344381) (28631571051950000000000) := by simp only [q11EdgeS005G024082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19862166899363310344381 : Int) * 28631571051950000000000 = (19862166899363310344381 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G024082P04AtanArgument) = q11EdgeS005G024082P04AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G024082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082P04AtanMagnitude = q11EdgeS005G024082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G024082P04AtanMagnitude = N3.frac (19862166899363310344381) (28631571051950000000000) := by simp only [q11EdgeS005G024082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (19862166899363310344381 : Int) * 1 ≤ (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082P04AtanReduced = N3.frac (19862166899363310344381) (28631571051950000000000) := by simp only [q11EdgeS005G024082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19862166899363310344381 : Int) * 28631571051950000000000 = (19862166899363310344381 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082P04AtanMagnitude = q11EdgeS005G024082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082P04AtanIndex_exact : atIdx q11EdgeS005G024082P04AtanReduced = q11EdgeS005G024082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G024082P04AtanReduced = N3.frac (19862166899363310344381) (28631571051950000000000) := by simp only [q11EdgeS005G024082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 28631571051950000000000 ≤ (19862166899363310344381 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 28631571051950000000000 ≤ (19862166899363310344381 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 28631571051950000000000 ≤ (19862166899363310344381 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G024082P04AtanIndex]
theorem q11EdgeS005G024082P04AtanRatio_exact : (q11EdgeS005G024082P04AtanReduced - (q11EdgeS005G024082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082P04AtanReduced * ((q11EdgeS005G024082P04AtanIndex : Rat) / 4)) = q11EdgeS005G024082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G024082P04AtanReduced = N3.frac (19862166899363310344381) (28631571051950000000000) := by simp only [q11EdgeS005G024082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G024082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G024082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G024082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((19862166899363310344381 : Int) * 4 - (3 : Int) * 28631571051950000000000) * (28631571051950000000000 : Int) = (-1611511389599189655619 : Int) * 28631571051950000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P04AtanReduced - ((q11EdgeS005G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1611511389599189655619) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19862166899363310344381 : Int) * (3 : Int) * (114526284207800000000000 : Int) = (59586500698089931033143 : Int) * 28631571051950000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P04AtanReduced * ((q11EdgeS005G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (59586500698089931033143) (114526284207800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 114526284207800000000000 + (59586500698089931033143 : Int) * 1) * (114526284207800000000000 : Int) = (174112784905889931033143 : Int) * 1 * 114526284207800000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082P04AtanReduced * ((q11EdgeS005G024082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (174112784905889931033143) (114526284207800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (114526284207800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (174112784905889931033143 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (174112784905889931033143 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1611511389599189655619 : Int) * 114526284207800000000000 * (174112784905889931033143 : Int) = (-6446045558396758622476 : Int) * 28631571051950000000000 * (174112784905889931033143 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082P04AtanReduced - ((q11EdgeS005G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P04AtanReduced * ((q11EdgeS005G024082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6446045558396758622476) (174112784905889931033143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082P04AtanRatio = N3.frac (-6446045558396758622476) (174112784905889931033143) := by simp only [q11EdgeS005G024082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (174112784905889931033143 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (174112784905889931033143 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-6446045558396758622476 : Int) * 174112784905889931033143 = (-6446045558396758622476 : Int) * 174112784905889931033143 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082P04AtanReduced - ((q11EdgeS005G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P04AtanReduced * ((q11EdgeS005G024082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082P04AtanDown_exact : rdn q11EdgeS005G024082P04AtanRatio = q11EdgeS005G024082P04AtanDown := by
  have hBridge1 : q11EdgeS005G024082P04AtanRatio = N3.frac (-6446045558396758622476) (174112784905889931033143) := by simp only [q11EdgeS005G024082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (174112784905889931033143 : Nat) := by decide +kernel
  have hInt3 : (-40706384936 : Int) * 174112784905889931033143 ≤ (-6446045558396758622476 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6446045558396758622476 : Int) * 1099511627776 < ((-40706384936 : Int)+1) * 174112784905889931033143 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082P04AtanRatio) = N3.frac (-40706384936) 1099511627776 := root129_rdn_cert (-40706384936 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-40706384936 : Int) * 137438953472 = (-5088298117 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082P04AtanRatio) = q11EdgeS005G024082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082P04AtanUp_exact : rup q11EdgeS005G024082P04AtanRatio = q11EdgeS005G024082P04AtanUp := by
  have hBridge1 : q11EdgeS005G024082P04AtanRatio = N3.frac (-6446045558396758622476) (174112784905889931033143) := by simp only [q11EdgeS005G024082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (174112784905889931033143 : Nat) := by decide +kernel
  have hInt3 : ((-40706384935 : Int)-1) * 174112784905889931033143 < (-6446045558396758622476 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-6446045558396758622476 : Int) * 1099511627776 ≤ (-40706384935 : Int) * 174112784905889931033143 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082P04AtanRatio) = N3.frac (-40706384935) 1099511627776 := root129_rup_cert (-40706384935 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P04AtanUp = N3.frac (-40706384935) (1099511627776) := by simp only [q11EdgeS005G024082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-40706384935 : Int) * 1099511627776 = (-40706384935 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082P04AtanRatio) = q11EdgeS005G024082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082P04AtanH0 : Rat := ((1189885825357915056047805725238800344467789148475085303135803028629025282276232393396777630619559427464960667012411 : Rat) / (495 * 2 ^ 370))
def q11EdgeS005G024082P04AtanH1 : Rat := ((20989674555393268135815557822270852244065887111265271631853075759977876725747471837686267021 : Rat) / (495 * 2 ^ 296))
def q11EdgeS005G024082P04AtanH2 : Rat := ((666606107309429913713765863789736027282115782907679705616844419070571 : Rat) / (495 * 2 ^ 222))
def q11EdgeS005G024082P04AtanH3 : Rat := ((35286764777197572492455187524701067391371300815 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G024082P04AtanH4 : Rat := ((207551108246717197691423 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G024082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P04AtanP1 : Rat := ((25890777727465745689 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G024082P04AtanP2 : Rat := ((670332371333036322751631856852822084721 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G024082P04AtanP3 : Rat := ((17355426429708674536525442282910683503232440802609798517769 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G024082P04AtanP4 : Rat := ((449345488056971696829358445718498754957920780049729701804574452539872501647841 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G024082P04AtanP5 : Rat := ((11633904154122668039273085720301134741470897457015526695563906756763285616833673278689534341907449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G024082P04AtanP6 : Rat := ((301210826557030389603048193254203893465258328386446738472245951127634986855617196257006048647043129453749269408737361 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G024082P04AtanH6_exact : hsum (-q11EdgeS005G024082P04AtanDown ^ 2) 6 0 = q11EdgeS005G024082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge8 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (-25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082P04AtanH5_exact : hsum (-q11EdgeS005G024082P04AtanDown ^ 2) 5 1 = q11EdgeS005G024082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge8 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (-25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-25890777727465745689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH6)) = q11EdgeS005G024082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P04AtanDown ^ 2) 5 0 q11EdgeS005G024082P04AtanH6 q11EdgeS005G024082P04AtanH5 q11EdgeS005G024082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f691aa212e7c127 : q11EdgeS005G024082P04AtanH4 = N3.frac (207551108246717197691423) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanH4_exact : hsum (-q11EdgeS005G024082P04AtanDown ^ 2) 4 2 = q11EdgeS005G024082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge8 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (-25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P04AtanH4 = N3.frac (207551108246717197691423) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2f691aa212e7c127
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25890777727465745689 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-25890777727465745689 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH5) = N3.frac (-25890777727465745689) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-25890777727465745689 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207551108246717197691423 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH5)) = N3.frac (207551108246717197691423) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207551108246717197691423 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207551108246717197691423 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH5)) = q11EdgeS005G024082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P04AtanDown ^ 2) 4 1 q11EdgeS005G024082P04AtanH5 q11EdgeS005G024082P04AtanH4 q11EdgeS005G024082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_73a4cd7a60b4e95e : q11EdgeS005G024082P04AtanH3 = N3.frac (35286764777197572492455187524701067391371300815) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanH3_exact : hsum (-q11EdgeS005G024082P04AtanDown ^ 2) 3 3 = q11EdgeS005G024082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge8 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (-25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P04AtanH3 = N3.frac (35286764777197572492455187524701067391371300815) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_73a4cd7a60b4e95e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P04AtanH4 = N3.frac (207551108246717197691423) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2f691aa212e7c127
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-25890777727465745689 : Int) * (207551108246717197691423 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-5373659610704937676770031310562462014525447 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH4) = N3.frac (-5373659610704937676770031310562462014525447) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-5373659610704937676770031310562462014525447 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35286764777197572492455187524701067391371300815 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH4)) = N3.frac (35286764777197572492455187524701067391371300815) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35286764777197572492455187524701067391371300815 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35286764777197572492455187524701067391371300815 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH4)) = q11EdgeS005G024082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P04AtanDown ^ 2) 3 2 q11EdgeS005G024082P04AtanH4 q11EdgeS005G024082P04AtanH3 q11EdgeS005G024082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_27fbce50eb8aed5c : q11EdgeS005G024082P04AtanH2 = N3.frac (666606107309429913713765863789736027282115782907679705616844419070571) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanH2_exact : hsum (-q11EdgeS005G024082P04AtanDown ^ 2) 2 4 = q11EdgeS005G024082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge8 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (-25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P04AtanH2 = N3.frac (666606107309429913713765863789736027282115782907679705616844419070571) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_27fbce50eb8aed5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P04AtanH3 = N3.frac (35286764777197572492455187524701067391371300815) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_73a4cd7a60b4e95e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-25890777727465745689 : Int) * (35286764777197572492455187524701067391371300815 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-130514540509684240848551922799966378080708310039892658093986919505 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH3) = N3.frac (-130514540509684240848551922799966378080708310039892658093986919505) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-130514540509684240848551922799966378080708310039892658093986919505 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (666606107309429913713765863789736027282115782907679705616844419070571 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH3)) = N3.frac (666606107309429913713765863789736027282115782907679705616844419070571) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (666606107309429913713765863789736027282115782907679705616844419070571 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (666606107309429913713765863789736027282115782907679705616844419070571 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH3)) = q11EdgeS005G024082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P04AtanDown ^ 2) 2 3 q11EdgeS005G024082P04AtanH3 q11EdgeS005G024082P04AtanH2 q11EdgeS005G024082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e852d558b8c3ea76 : q11EdgeS005G024082P04AtanH1 = N3.frac (20989674555393268135815557822270852244065887111265271631853075759977876725747471837686267021) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanH1_exact : hsum (-q11EdgeS005G024082P04AtanDown ^ 2) 1 5 = q11EdgeS005G024082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge8 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (-25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P04AtanH1 = N3.frac (20989674555393268135815557822270852244065887111265271631853075759977876725747471837686267021) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e852d558b8c3ea76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P04AtanH2 = N3.frac (666606107309429913713765863789736027282115782907679705616844419070571) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_27fbce50eb8aed5c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-25890777727465745689 : Int) * (666606107309429913713765863789736027282115782907679705616844419070571 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-17258950556119628827788339450860041777380698414695952832122623989180428061937944830018419 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH2) = N3.frac (-17258950556119628827788339450860041777380698414695952832122623989180428061937944830018419) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-17258950556119628827788339450860041777380698414695952832122623989180428061937944830018419 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20989674555393268135815557822270852244065887111265271631853075759977876725747471837686267021 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH2)) = N3.frac (20989674555393268135815557822270852244065887111265271631853075759977876725747471837686267021) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20989674555393268135815557822270852244065887111265271631853075759977876725747471837686267021 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20989674555393268135815557822270852244065887111265271631853075759977876725747471837686267021 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH2)) = q11EdgeS005G024082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P04AtanDown ^ 2) 1 4 q11EdgeS005G024082P04AtanH2 q11EdgeS005G024082P04AtanH1 q11EdgeS005G024082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6bf3dc3db1b596cf : q11EdgeS005G024082P04AtanH0 = N3.frac (1189885825357915056047805725238800344467789148475085303135803028629025282276232393396777630619559427464960667012411) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanH0_exact : hsum (-q11EdgeS005G024082P04AtanDown ^ 2) 0 6 = q11EdgeS005G024082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge8 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (-25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P04AtanH0 = N3.frac (1189885825357915056047805725238800344467789148475085303135803028629025282276232393396777630619559427464960667012411) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6bf3dc3db1b596cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P04AtanH1 = N3.frac (20989674555393268135815557822270852244065887111265271631853075759977876725747471837686267021) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e852d558b8c3ea76
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-25890777727465745689 : Int) * (20989674555393268135815557822270852244065887111265271631853075759977876725747471837686267021 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-543438998485530504814199661778807968396821915563872928308619021220828373860334426102117681712132727866533622469 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH1) = N3.frac (-543438998485530504814199661778807968396821915563872928308619021220828373860334426102117681712132727866533622469) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-543438998485530504814199661778807968396821915563872928308619021220828373860334426102117681712132727866533622469 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1189885825357915056047805725238800344467789148475085303135803028629025282276232393396777630619559427464960667012411 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH1)) = N3.frac (1189885825357915056047805725238800344467789148475085303135803028629025282276232393396777630619559427464960667012411) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1189885825357915056047805725238800344467789148475085303135803028629025282276232393396777630619559427464960667012411 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1189885825357915056047805725238800344467789148475085303135803028629025282276232393396777630619559427464960667012411 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P04AtanDown ^ 2)) * q11EdgeS005G024082P04AtanH1)) = q11EdgeS005G024082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P04AtanDown ^ 2) 0 5 q11EdgeS005G024082P04AtanH1 q11EdgeS005G024082P04AtanH0 q11EdgeS005G024082P04AtanH1_exact hBridge33
theorem q11EdgeS005G024082P04AtanP0_exact : (q11EdgeS005G024082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G024082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_33313acf9610c8c0 : q11EdgeS005G024082P04AtanP1 = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanP1_exact : (q11EdgeS005G024082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G024082P04AtanP1 = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_33313acf9610c8c0
  have hBridge2 : q11EdgeS005G024082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge10 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25890777727465745689 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P04AtanP0 * (q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25890777727465745689 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (25890777727465745689 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P04AtanP0 * (q11EdgeS005G024082P04AtanDown ^ 2)) = q11EdgeS005G024082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04AtanDown ^ 2) 0 q11EdgeS005G024082P04AtanP0 q11EdgeS005G024082P04AtanP1 q11EdgeS005G024082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9173c3108f6ec168 : q11EdgeS005G024082P04AtanP2 = N3.frac (670332371333036322751631856852822084721) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanP2_exact : (q11EdgeS005G024082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G024082P04AtanP2 = N3.frac (670332371333036322751631856852822084721) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9173c3108f6ec168
  have hBridge2 : q11EdgeS005G024082P04AtanP1 = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_33313acf9610c8c0
  have hBridge3 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge10 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25890777727465745689 : Int) * (25890777727465745689 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (670332371333036322751631856852822084721 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P04AtanP1 * (q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (670332371333036322751631856852822084721) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (670332371333036322751631856852822084721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (670332371333036322751631856852822084721 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P04AtanP1 * (q11EdgeS005G024082P04AtanDown ^ 2)) = q11EdgeS005G024082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04AtanDown ^ 2) 1 q11EdgeS005G024082P04AtanP1 q11EdgeS005G024082P04AtanP2 q11EdgeS005G024082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_00fccae07c575b94 : q11EdgeS005G024082P04AtanP3 = N3.frac (17355426429708674536525442282910683503232440802609798517769) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanP3_exact : (q11EdgeS005G024082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G024082P04AtanP3 = N3.frac (17355426429708674536525442282910683503232440802609798517769) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_00fccae07c575b94
  have hBridge2 : q11EdgeS005G024082P04AtanP2 = N3.frac (670332371333036322751631856852822084721) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9173c3108f6ec168
  have hBridge3 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge10 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (670332371333036322751631856852822084721 : Int) * (25890777727465745689 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (17355426429708674536525442282910683503232440802609798517769 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P04AtanP2 * (q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (17355426429708674536525442282910683503232440802609798517769) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17355426429708674536525442282910683503232440802609798517769 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (17355426429708674536525442282910683503232440802609798517769 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P04AtanP2 * (q11EdgeS005G024082P04AtanDown ^ 2)) = q11EdgeS005G024082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04AtanDown ^ 2) 2 q11EdgeS005G024082P04AtanP2 q11EdgeS005G024082P04AtanP3 q11EdgeS005G024082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b482abba6109d7a7 : q11EdgeS005G024082P04AtanP4 = N3.frac (449345488056971696829358445718498754957920780049729701804574452539872501647841) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanP4_exact : (q11EdgeS005G024082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G024082P04AtanP4 = N3.frac (449345488056971696829358445718498754957920780049729701804574452539872501647841) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b482abba6109d7a7
  have hBridge2 : q11EdgeS005G024082P04AtanP3 = N3.frac (17355426429708674536525442282910683503232440802609798517769) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_00fccae07c575b94
  have hBridge3 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge10 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17355426429708674536525442282910683503232440802609798517769 : Int) * (25890777727465745689 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (449345488056971696829358445718498754957920780049729701804574452539872501647841 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P04AtanP3 * (q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (449345488056971696829358445718498754957920780049729701804574452539872501647841) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (449345488056971696829358445718498754957920780049729701804574452539872501647841 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (449345488056971696829358445718498754957920780049729701804574452539872501647841 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P04AtanP3 * (q11EdgeS005G024082P04AtanDown ^ 2)) = q11EdgeS005G024082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04AtanDown ^ 2) 3 q11EdgeS005G024082P04AtanP3 q11EdgeS005G024082P04AtanP4 q11EdgeS005G024082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_599f51471dacff85 : q11EdgeS005G024082P04AtanP5 = N3.frac (11633904154122668039273085720301134741470897457015526695563906756763285616833673278689534341907449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanP5_exact : (q11EdgeS005G024082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G024082P04AtanP5 = N3.frac (11633904154122668039273085720301134741470897457015526695563906756763285616833673278689534341907449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_599f51471dacff85
  have hBridge2 : q11EdgeS005G024082P04AtanP4 = N3.frac (449345488056971696829358445718498754957920780049729701804574452539872501647841) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b482abba6109d7a7
  have hBridge3 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge10 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (449345488056971696829358445718498754957920780049729701804574452539872501647841 : Int) * (25890777727465745689 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (11633904154122668039273085720301134741470897457015526695563906756763285616833673278689534341907449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P04AtanP4 * (q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (11633904154122668039273085720301134741470897457015526695563906756763285616833673278689534341907449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11633904154122668039273085720301134741470897457015526695563906756763285616833673278689534341907449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (11633904154122668039273085720301134741470897457015526695563906756763285616833673278689534341907449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P04AtanP4 * (q11EdgeS005G024082P04AtanDown ^ 2)) = q11EdgeS005G024082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04AtanDown ^ 2) 4 q11EdgeS005G024082P04AtanP4 q11EdgeS005G024082P04AtanP5 q11EdgeS005G024082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e7c9657d56fe7a61 : q11EdgeS005G024082P04AtanP6 = N3.frac (301210826557030389603048193254203893465258328386446738472245951127634986855617196257006048647043129453749269408737361) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanP6_exact : (q11EdgeS005G024082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G024082P04AtanP6 = N3.frac (301210826557030389603048193254203893465258328386446738472245951127634986855617196257006048647043129453749269408737361) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e7c9657d56fe7a61
  have hBridge2 : q11EdgeS005G024082P04AtanP5 = N3.frac (11633904154122668039273085720301134741470897457015526695563906756763285616833673278689534341907449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_599f51471dacff85
  have hBridge3 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5088298117 : Int) * (-5088298117 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (25890777727465745689 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P04AtanDown ^ 2) = (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanDown) := pow_two q11EdgeS005G024082P04AtanDown
  have hBridge10 : (q11EdgeS005G024082P04AtanDown ^ 2) = N3.frac (25890777727465745689) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11633904154122668039273085720301134741470897457015526695563906756763285616833673278689534341907449 : Int) * (25890777727465745689 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (301210826557030389603048193254203893465258328386446738472245951127634986855617196257006048647043129453749269408737361 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P04AtanP5 * (q11EdgeS005G024082P04AtanDown ^ 2)) = N3.frac (301210826557030389603048193254203893465258328386446738472245951127634986855617196257006048647043129453749269408737361) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301210826557030389603048193254203893465258328386446738472245951127634986855617196257006048647043129453749269408737361 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (301210826557030389603048193254203893465258328386446738472245951127634986855617196257006048647043129453749269408737361 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P04AtanP5 * (q11EdgeS005G024082P04AtanDown ^ 2)) = q11EdgeS005G024082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P04AtanDown ^ 2) 5 q11EdgeS005G024082P04AtanP5 q11EdgeS005G024082P04AtanP6 q11EdgeS005G024082P04AtanP5_exact hBridge19
def q11EdgeS005G024082P04AtanSeries : QI := ⟨((-1486760007909774722034048584096199838531175850881502963891347980700932979400727448757138841692545854858556998485214987462389831706588165318542693019 : Rat) / (6435 * 2 ^ 481)), ((-1486760007873234039338269682785349256124379413720296976328610007479898907653127703711342499303627633675969383347742486694948159740504757218868391269 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS005G024082P04AtanShifted : QI := ⟨((2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949 : Rat) / (613689422607421875 * 2 ^ 481)), ((2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS005G024082P04AtanPositive : QI := ⟨((2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949 : Rat) / (613689422607421875 * 2 ^ 481)), ((2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811 : Rat) / (613689422607421875 * 2 ^ 481))⟩
def q11EdgeS005G024082P04AtanValue : QI := ⟨((-333424574705 : Rat) / 549755813888), ((-20839035919 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_bde791849a2f0026 : q11EdgeS005G024082P04AtanSeries.lo = N3.frac (-1486760007909774722034048584096199838531175850881502963891347980700932979400727448757138841692545854858556998485214987462389831706588165318542693019) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e86d9f64ebac82d : q11EdgeS005G024082P04AtanSeries.hi = N3.frac (-1486760007873234039338269682785349256124379413720296976328610007479898907653127703711342499303627633675969383347742486694948159740504757218868391269) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanSeries_exact : atser q11EdgeS005G024082P04AtanRatio = q11EdgeS005G024082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082P04AtanRatio q11EdgeS005G024082P04AtanDown q11EdgeS005G024082P04AtanUp q11EdgeS005G024082P04AtanH0 q11EdgeS005G024082P04AtanP6 q11EdgeS005G024082P04AtanSeries
    q11EdgeS005G024082P04AtanDown_exact q11EdgeS005G024082P04AtanUp_exact q11EdgeS005G024082P04AtanH0_exact q11EdgeS005G024082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P04AtanDown = N3.frac (-5088298117) (137438953472) := by simp only [q11EdgeS005G024082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P04AtanUp = N3.frac (-40706384935) (1099511627776) := by simp only [q11EdgeS005G024082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P04AtanH0 = N3.frac (1189885825357915056047805725238800344467789148475085303135803028629025282276232393396777630619559427464960667012411) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6bf3dc3db1b596cf
  have hBridge7 : q11EdgeS005G024082P04AtanP6 = N3.frac (301210826557030389603048193254203893465258328386446738472245951127634986855617196257006048647043129453749269408737361) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e7c9657d56fe7a61
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-5088298117 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-5088298117 : Int) * (1189885825357915056047805725238800344467789148475085303135803028629025282276232393396777630619559427464960667012411 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (-6054493804613670030733999333714407168094402891338809969360280745855966435351546761175226851749225778139557445438314906930087 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanH0) = N3.frac (-6054493804613670030733999333714407168094402891338809969360280745855966435351546761175226851749225778139557445438314906930087) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G024082P04AtanDown) = N3.frac (5088298117) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5088298117) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5088298117 : Int) * (301210826557030389603048193254203893465258328386446738472245951127634986855617196257006048647043129453749269408737361 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1532650481590151324528966499195617773453342557247324587689120529883619130280756730587343325388359953217299646122604017323849237 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G024082P04AtanDown) * q11EdgeS005G024082P04AtanP6) = N3.frac (1532650481590151324528966499195617773453342557247324587689120529883619130280756730587343325388359953217299646122604017323849237) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1532650481590151324528966499195617773453342557247324587689120529883619130280756730587343325388359953217299646122604017323849237 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1532650481590151324528966499195617773453342557247324587689120529883619130280756730587343325388359953217299646122604017323849237 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G024082P04AtanDown) * q11EdgeS005G024082P04AtanP6) / (13 : Rat)) = N3.frac (1532650481590151324528966499195617773453342557247324587689120529883619130280756730587343325388359953217299646122604017323849237) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-6054493804613670030733999333714407168094402891338809969360280745855966435351546761175226851749225778139557445438314906930087 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1532650481590151324528966499195617773453342557247324587689120529883619130280756730587343325388359953217299646122604017323849237 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-1486760007909774722034048584096199838531175850881502963891347980700932979400727448757138841692545854858556998485214987462389831706588165318542693019 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanH0) - (((-q11EdgeS005G024082P04AtanDown) * q11EdgeS005G024082P04AtanP6) / (13 : Rat))) = N3.frac (-1486760007909774722034048584096199838531175850881502963891347980700932979400727448757138841692545854858556998485214987462389831706588165318542693019) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-6054493804613670030733999333714407168094402891338809969360280745855966435351546761175226851749225778139557445438314906930087 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1532650481590151324528966499195617773453342557247324587689120529883619130280756730587343325388359953217299646122604017323849237 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-1486760007909774720516724607321950027247499016677841368172538849026081637588498124172355902714596691577087106350738633777263182045210188167931948389 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanH0) + (((-q11EdgeS005G024082P04AtanDown) * q11EdgeS005G024082P04AtanP6) / (13 : Rat))) = N3.frac (-1486760007909774720516724607321950027247499016677841368172538849026081637588498124172355902714596691577087106350738633777263182045210188167931948389) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-40706384935 : Int) * 137438953472 - (-5088298117 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G024082P04AtanUp - q11EdgeS005G024082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1486760007909774720516724607321950027247499016677841368172538849026081637588498124172355902714596691577087106350738633777263182045210188167931948389 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (-1486760007873234039338269682785349256124379413720296976328610007479898907653127703711342499303627633675969383347742486694948159740504757218868391269 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanH0) + (((-q11EdgeS005G024082P04AtanDown) * q11EdgeS005G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P04AtanUp - q11EdgeS005G024082P04AtanDown)) = N3.frac (-1486760007873234039338269682785349256124379413720296976328610007479898907653127703711342499303627633675969383347742486694948159740504757218868391269) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G024082P04AtanSeries.lo = N3.frac (-1486760007909774722034048584096199838531175850881502963891347980700932979400727448757138841692545854858556998485214987462389831706588165318542693019) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bde791849a2f0026
  have hBridge53 : q11EdgeS005G024082P04AtanSeries.hi = N3.frac (-1486760007873234039338269682785349256124379413720296976328610007479898907653127703711342499303627633675969383347742486694948159740504757218868391269) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9e86d9f64ebac82d
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1486760007909774722034048584096199838531175850881502963891347980700932979400727448757138841692545854858556998485214987462389831706588165318542693019 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (-1486760007909774722034048584096199838531175850881502963891347980700932979400727448757138841692545854858556998485214987462389831706588165318542693019 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanH0) - (((-q11EdgeS005G024082P04AtanDown) * q11EdgeS005G024082P04AtanP6) / (13 : Rat))) = q11EdgeS005G024082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1486760007873234039338269682785349256124379413720296976328610007479898907653127703711342499303627633675969383347742486694948159740504757218868391269 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (-1486760007873234039338269682785349256124379413720296976328610007479898907653127703711342499303627633675969383347742486694948159740504757218868391269 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G024082P04AtanDown * q11EdgeS005G024082P04AtanH0) + (((-q11EdgeS005G024082P04AtanDown) * q11EdgeS005G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P04AtanUp - q11EdgeS005G024082P04AtanDown)) = q11EdgeS005G024082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_94f0069ae84a6199 : q11EdgeS005G024082P04AtanShifted.lo = N3.frac (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8a1e0f3f6a6d1c7 : q11EdgeS005G024082P04AtanShifted.hi = N3.frac (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanShifted_exact : atanS q11EdgeS005G024082P04AtanReduced = q11EdgeS005G024082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082P04AtanReduced q11EdgeS005G024082P04AtanRatio q11EdgeS005G024082P04AtanIndex q11EdgeS005G024082P04AtanSeries q11EdgeS005G024082P04AtanShifted
    q11EdgeS005G024082P04AtanIndex_exact q11EdgeS005G024082P04AtanRatio_exact q11EdgeS005G024082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P04AtanSeries.lo = N3.frac (-1486760007909774722034048584096199838531175850881502963891347980700932979400727448757138841692545854858556998485214987462389831706588165318542693019) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bde791849a2f0026
  have hBridge9 : q11EdgeS005G024082P04AtanSeries.hi = N3.frac (-1486760007873234039338269682785349256124379413720296976328610007479898907653127703711342499303627633675969383347742486694948159740504757218868391269) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9e86d9f64ebac82d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (-1486760007909774722034048584096199838531175850881502963891347980700932979400727448757138841692545854858556998485214987462389831706588165318542693019 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G024082P04AtanSeries.lo) = N3.frac (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (-1486760007873234039338269682785349256124379413720296976328610007479898907653127703711342499303627633675969383347742486694948159740504757218868391269 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) = (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G024082P04AtanSeries.hi) = N3.frac (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082P04AtanShifted.lo = N3.frac (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_94f0069ae84a6199
  have hBridge21 : q11EdgeS005G024082P04AtanShifted.hi = N3.frac (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8a1e0f3f6a6d1c7
  have hInt22 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G024082P04AtanSeries.lo) = q11EdgeS005G024082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G024082P04AtanSeries.hi) = q11EdgeS005G024082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_34aab5c96d8a258e : q11EdgeS005G024082P04AtanPositive.lo = N3.frac (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8289799f2384d3e : q11EdgeS005G024082P04AtanPositive.hi = N3.frac (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P04AtanPositive_exact : atanP q11EdgeS005G024082P04AtanMagnitude = q11EdgeS005G024082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082P04AtanMagnitude q11EdgeS005G024082P04AtanReduced q11EdgeS005G024082P04AtanShifted q11EdgeS005G024082P04AtanPositive
    q11EdgeS005G024082P04AtanReduced_exact q11EdgeS005G024082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P04AtanMagnitude = N3.frac (19862166899363310344381) (28631571051950000000000) := by simp only [q11EdgeS005G024082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (19862166899363310344381 : Int) * 1 ≤ (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P04AtanShifted.lo = N3.frac (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_94f0069ae84a6199
  have hBridge10 : q11EdgeS005G024082P04AtanShifted.hi = N3.frac (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e8a1e0f3f6a6d1c7
  have hBridge11 : q11EdgeS005G024082P04AtanPositive.lo = N3.frac (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34aab5c96d8a258e
  have hBridge12 : q11EdgeS005G024082P04AtanPositive.hi = N3.frac (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a8289799f2384d3e
  have hInt13 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G024082P04AtanShifted.lo = q11EdgeS005G024082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) = (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G024082P04AtanShifted.hi = q11EdgeS005G024082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G024082P04AtanValue_exact : atanI q11EdgeS005G024082P04AtanArgument = q11EdgeS005G024082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082P04AtanArgument q11EdgeS005G024082P04AtanMagnitude q11EdgeS005G024082P04AtanPositive q11EdgeS005G024082P04AtanValue
    q11EdgeS005G024082P04AtanMagnitude_exact q11EdgeS005G024082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P04AtanArgument = N3.frac (-19862166899363310344381) (28631571051950000000000) := by simp only [q11EdgeS005G024082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-19862166899363310344381 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P04AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P04AtanPositive.lo = N3.frac (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_34aab5c96d8a258e
  have hBridge10 : q11EdgeS005G024082P04AtanPositive.hi = N3.frac (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a8289799f2384d3e
  have hBridge11 : (-q11EdgeS005G024082P04AtanPositive.hi) = N3.frac (-2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811) (((613689422607421875 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-666849149410 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) ≤ (-2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1570778451480583041356650340576956635682506375385367225099848820129149553600215364134186902180309265709033622931274742327694528686733823373270874811978784559857664 rfl
  have hInt14 : (-2323829857130020402393202639250830432612788933733189946813492747729820913295410085493108782566018961109699895437477409573779265055502833803674736748162694425616811 : Int) * 1099511627776 < ((-666849149410 : Int)+1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2260789679257372053732418677542669443398500446828585670213161402341947846932543685371842183591932485849935169367280940490185667597793023692841125188021215440142335 rfl
  have hBridge15 : (rdn (-q11EdgeS005G024082P04AtanPositive.hi)) = N3.frac (-666849149410) 1099511627776 := root129_rdn_cert (-666849149410 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G024082P04AtanPositive.lo) = N3.frac (-2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949) (((613689422607421875 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-666849149408 : Int)-1) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) < (-2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1570778614796387380722561938943203785693492623532785943866165263404163169921275062281205238018135236012539977358002084332771716943477648662513375671612599567384575 rfl
  have hInt19 : (-2323829857126535611330279607906090766396446237208699205282337883292991131719333854956059023972695386594019968118532512643440534761311863255394143143408013769956949 : Int) * 1099511627776 ≤ (-666849149408 : Int) * ((613689422607421875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2260789515941567714366507079176422293387514198681166951446844959066934230611483987224823847754106515546428814940553598485108479341049198403598624328387400432615424 rfl
  have hBridge20 : (rup (-q11EdgeS005G024082P04AtanPositive.lo)) = N3.frac (-666849149408) 1099511627776 := root129_rup_cert (-666849149408 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P04AtanValue.lo = N3.frac (-333424574705) (549755813888) := by simp only [q11EdgeS005G024082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G024082P04AtanValue.hi = N3.frac (-20839035919) (34359738368) := by simp only [q11EdgeS005G024082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-666849149410 : Int) * 549755813888 = (-333424574705 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G024082P04AtanPositive.hi)) = q11EdgeS005G024082P04AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-666849149408 : Int) * 34359738368 = (-20839035919 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G024082P04AtanPositive.lo)) = q11EdgeS005G024082P04AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G024082P04 : EV := ⟨⟨((24933431919 : Rat) / 274877906944), ((99733727679 : Rat) / 1099511627776)⟩, ⟨((-43853928313 : Rat) / 1099511627776), ((-5481741039 : Rat) / 137438953472)⟩, ⟨((-333424574705 : Rat) / 549755813888), ((-20839035919 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS005G024082P04AtU_exact : edge q11EdgeS005G024082P04U q11EdgeS005G024082Y = q11EdgeS005G024082P04 := by
  refine q11Edge082_exact q11EdgeS005G024082P04U q11EdgeS005G024082Y q11EdgeS005G024082P04LogArgument q11EdgeS005G024082P04AtanArgument q11EdgeS005G024082P04LogValue q11EdgeS005G024082P04AtanValue q11EdgeS005G024082P04
    q11EdgeS005G024082P04LogArgument_exact q11EdgeS005G024082P04AtanArgument_exact q11EdgeS005G024082P04LogValue_exact q11EdgeS005G024082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P04U = N3.frac (-19862166899363310344381) (36264348921754399405000) := by simp only [q11EdgeS005G024082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-19862166899363310344381 : Int) * 1 < (0 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G024082P04U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082P04LogValue.lo = N3.frac (-43853928313) (549755813888) := by simp only [q11EdgeS005G024082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082P04LogValue.hi = N3.frac (-5481741039) (68719476736) := by simp only [q11EdgeS005G024082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-43853928313 : Int) * (1099511627776 : Int) = (-43853928313 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.lo) = N3.frac (-43853928313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-5481741039 : Int) * (137438953472 : Int) = (-5481741039 : Int) * 2 * 68719476736 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.hi) = N3.frac (-5481741039) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082P04AtanValue.lo = N3.frac (-333424574705) (549755813888) := by simp only [q11EdgeS005G024082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082P04AtanValue.hi = N3.frac (-20839035919) (34359738368) := by simp only [q11EdgeS005G024082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-5481741039 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-142920694511 : Int) * 137438953472 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.hi) - (1 : Rat)) = N3.frac (-142920694511) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (4984134164149376268435099484160000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-19862166899363310344381 : Int) * (-142920694511 : Int) * (4984134164149376268435099484160000 : Int) = (2838714687750399758130963106392691 : Int) * 36264348921754399405000 * 137438953472 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.hi) - (1 : Rat))) = N3.frac (2838714687750399758130963106392691) (4984134164149376268435099484160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (-333424574705 : Int) * (31150838525933601677719371776 : Int) = (-14916358439269403454569921875 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082P04AtanValue.lo) = N3.frac (-14916358439269403454569921875) (31150838525933601677719371776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4984134164149376268435099484160000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (4984134164149376268435099484160000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2838714687750399758130963106392691 : Int) * 31150838525933601677719371776 + (-14916358439269403454569921875 : Int) * 4984134164149376268435099484160000) * (4984134164149376268435099484160000 : Int) = (452097337467295205399775606392691 : Int) * 4984134164149376268435099484160000 * 31150838525933601677719371776 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P04AtanValue.lo)) = N3.frac (452097337467295205399775606392691) (4984134164149376268435099484160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-43853928313 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1143365556089 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1143365556089) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-19862166899363310344381 : Int) * (-1143365556089 : Int) * (39873073313195010147480795873280000 : Int) = (22709717502023060231947068161485909 : Int) * 36264348921754399405000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.lo) - (1 : Rat))) = N3.frac (22709717502023060231947068161485909) (39873073313195010147480795873280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1946927407870850104857460736 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (-20839035919 : Int) * (1946927407870850104857460736 : Int) = (-932272402451541664050078125 : Int) * 7252869784350879881 * 34359738368 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082P04AtanValue.hi) = N3.frac (-932272402451541664050078125) (1946927407870850104857460736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1946927407870850104857460736 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((22709717502023060231947068161485909 : Int) * 1946927407870850104857460736 + (-932272402451541664050078125 : Int) * 39873073313195010147480795873280000) * (39873073313195010147480795873280000 : Int) = (3616778699815486952201468161485909 : Int) * 39873073313195010147480795873280000 * 1946927407870850104857460736 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P04AtanValue.hi)) = N3.frac (3616778699815486952201468161485909) (39873073313195010147480795873280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4984134164149376268435099484160000 : Nat) := by decide +kernel
  have hInt79 : (99733727676 : Int) * 4984134164149376268435099484160000 ≤ (452097337467295205399775606392691 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (452097337467295205399775606392691 : Int) * 1099511627776 < ((99733727676 : Int)+1) * 4984134164149376268435099484160000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P04AtanValue.lo))) = N3.frac (99733727676) 1099511627776 := root129_rdn_cert (99733727676 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (39873073313195010147480795873280000 : Nat) := by decide +kernel
  have hInt83 : ((99733727679 : Int)-1) * 39873073313195010147480795873280000 < (3616778699815486952201468161485909 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3616778699815486952201468161485909 : Int) * 1099511627776 ≤ (99733727679 : Int) * 39873073313195010147480795873280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P04AtanValue.hi))) = N3.frac (99733727679) 1099511627776 := root129_rup_cert (99733727679 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082P04.g.lo = N3.frac (24933431919) (274877906944) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (99733727676 : Int) * 274877906944 = (24933431919 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P04AtanValue.lo))) = q11EdgeS005G024082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082P04.g.hi = N3.frac (99733727679) (1099511627776) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (99733727679 : Int) * 1099511627776 = (99733727679 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P04AtanValue.hi))) = q11EdgeS005G024082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082P04.l.lo = N3.frac (-43853928313) (1099511627776) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-43853928313 : Int) * 1099511627776 = (-43853928313 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.lo) = q11EdgeS005G024082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082P04.l.hi = N3.frac (-5481741039) (137438953472) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-5481741039 : Int) * 137438953472 = (-5481741039 : Int) * 137438953472 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P04LogValue.hi) = q11EdgeS005G024082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082P04.a.lo = N3.frac (-333424574705) (549755813888) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-333424574705 : Int) * 549755813888 = (-333424574705 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082P04AtanValue.lo = q11EdgeS005G024082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082P04.a.hi = N3.frac (-20839035919) (34359738368) := by simp only [q11EdgeS005G024082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-20839035919 : Int) * 34359738368 = (-20839035919 : Int) * 34359738368 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082P04AtanValue.hi = q11EdgeS005G024082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082P04_exact : edge (q11EdgeS005G024082X - pinnedEdge 4) q11EdgeS005G024082Y = q11EdgeS005G024082P04 := by
  rw [q11EdgeS005G024082P04U_exact]
  exact q11EdgeS005G024082P04AtU_exact

end Li2Lean.P0.Q11Data
end
