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

def q11EdgeS005G024082F03U : Rat := ((134261316018092887126869 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082F03LogArgument : Rat := ((18845867839813066901711936863793621977701743161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082F03AtanArgument : Rat := ((134261316018092887126869 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082F03U_exact : q11EdgeS005G024082X + frequencyEdge 3 = q11EdgeS005G024082F03U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 2 + (7 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (134261316018092887126869 : Int) * 36264348921754399405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X + frequencyEdge 3) = N3.frac (134261316018092887126869) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082F03U = N3.frac (134261316018092887126869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (134261316018092887126869 : Int) * 36264348921754399405000 = (134261316018092887126869 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X + frequencyEdge 3) = q11EdgeS005G024082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082F03LogArgument_exact : q11EdgeS005G024082F03U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082F03LogArgument := by
  have hBridge1 : q11EdgeS005G024082F03U = N3.frac (134261316018092887126869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134261316018092887126869 : Int) * (134261316018092887126869 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (18026100978910205672113134363793621977701743161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F03U * q11EdgeS005G024082F03U) = N3.frac (18026100978910205672113134363793621977701743161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03U ^ 2) = (q11EdgeS005G024082F03U * q11EdgeS005G024082F03U) := pow_two q11EdgeS005G024082F03U
  have hBridge8 : (q11EdgeS005G024082F03U ^ 2) = N3.frac (18026100978910205672113134363793621977701743161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((18026100978910205672113134363793621977701743161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (18845867839813066901711936863793621977701743161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082F03U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (18845867839813066901711936863793621977701743161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082F03LogArgument = N3.frac (18845867839813066901711936863793621977701743161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (18845867839813066901711936863793621977701743161 : Int) * 1315103002718749470738998702472264354025000000 = (18845867839813066901711936863793621977701743161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082F03U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082F03AtanArgument_exact : q11EdgeS005G024082F03U / q11EdgeS005G024082Y = q11EdgeS005G024082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G024082F03U = N3.frac (134261316018092887126869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (134261316018092887126869 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (134261316018092887126869 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F03U / q11EdgeS005G024082Y) = N3.frac (134261316018092887126869) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082F03AtanArgument = N3.frac (134261316018092887126869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (134261316018092887126869 : Int) * 28631571051950000000000 = (134261316018092887126869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082F03U / q11EdgeS005G024082Y) = q11EdgeS005G024082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082F03LogK : Int := 4
def q11EdgeS005G024082F03LogDown : Rat := ((984773188039 : Rat) / 1099511627776)
def q11EdgeS005G024082F03LogUp : Rat := ((123096648505 : Rat) / 137438953472)
def q11EdgeS005G024082F03LogY : Rat := ((-114738439737 : Rat) / 2084284815815)
theorem q11EdgeS005G024082F03LogK_exact : logRed q11EdgeS005G024082F03LogArgument = q11EdgeS005G024082F03LogK := by
  have hBridge1 : q11EdgeS005G024082F03LogArgument = N3.frac (18845867839813066901711936863793621977701743161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-334242718478204739745347302824434377290693559 : Int) * 18845867839813066901711936863793621977701743161 + (4789810445142165143024284485256275527635770039 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082F03LogArgument.num = (18845867839813066901711936863793621977701743161 : Int) ∧ q11EdgeS005G024082F03LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (-334242718478204739745347302824434377290693559) (4789810445142165143024284485256275527635770039) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 153 ≤ 18845867839813066901711936863793621977701743161 := by decide +kernel
  have hInt6 : (18845867839813066901711936863793621977701743161 : Nat) < 2 ^ (153 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 18845867839813066901711936863793621977701743161 = 153 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hInt9 : (1315103002718749470738998702472264354025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1315103002718749470738998702472264354025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (21041648043499991531823979239556229664400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (18845867839813066901711936863793621977701743161 : Int) * 1 * (21041648043499991531823979239556229664400000000 : Int) = (18845867839813066901711936863793621977701743161 : Int) * 1315103002718749470738998702472264354025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F03LogArgument / pow2z (4 : Int)) = N3.frac (18845867839813066901711936863793621977701743161) (21041648043499991531823979239556229664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (21041648043499991531823979239556229664400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (18845867839813066901711936863793621977701743161 : Int) * 3 ≤ (4 : Int) * 21041648043499991531823979239556229664400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (21041648043499991531823979239556229664400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 21041648043499991531823979239556229664400000000 ≤ (18845867839813066901711936863793621977701743161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (153 : Int) - 149 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18845867839813066901711936863793621977701743161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G024082F03LogDown_exact : rdn (q11EdgeS005G024082F03LogArgument / pow2z q11EdgeS005G024082F03LogK) = q11EdgeS005G024082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G024082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F03LogArgument = N3.frac (18845867839813066901711936863793621977701743161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21041648043499991531823979239556229664400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18845867839813066901711936863793621977701743161 : Int) * 1 * (21041648043499991531823979239556229664400000000 : Int) = (18845867839813066901711936863793621977701743161 : Int) * 1315103002718749470738998702472264354025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F03LogArgument / pow2z q11EdgeS005G024082F03LogK) = N3.frac (18845867839813066901711936863793621977701743161) (21041648043499991531823979239556229664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21041648043499991531823979239556229664400000000 : Nat) := by decide +kernel
  have hInt17 : (984773188039 : Int) * 21041648043499991531823979239556229664400000000 ≤ (18845867839813066901711936863793621977701743161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (18845867839813066901711936863793621977701743161 : Int) * 1099511627776 < ((984773188039 : Int)+1) * 21041648043499991531823979239556229664400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082F03LogArgument / pow2z q11EdgeS005G024082F03LogK)) = N3.frac (984773188039) 1099511627776 := root129_rdn_cert (984773188039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082F03LogDown = N3.frac (984773188039) (1099511627776) := by simp only [q11EdgeS005G024082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (984773188039 : Int) * 1099511627776 = (984773188039 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082F03LogArgument / pow2z q11EdgeS005G024082F03LogK)) = q11EdgeS005G024082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082F03LogUp_exact : rup (q11EdgeS005G024082F03LogArgument / pow2z q11EdgeS005G024082F03LogK) = q11EdgeS005G024082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G024082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G024082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F03LogArgument = N3.frac (18845867839813066901711936863793621977701743161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21041648043499991531823979239556229664400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18845867839813066901711936863793621977701743161 : Int) * 1 * (21041648043499991531823979239556229664400000000 : Int) = (18845867839813066901711936863793621977701743161 : Int) * 1315103002718749470738998702472264354025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F03LogArgument / pow2z q11EdgeS005G024082F03LogK) = N3.frac (18845867839813066901711936863793621977701743161) (21041648043499991531823979239556229664400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21041648043499991531823979239556229664400000000 : Nat) := by decide +kernel
  have hInt17 : ((984773188040 : Int)-1) * 21041648043499991531823979239556229664400000000 < (18845867839813066901711936863793621977701743161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (18845867839813066901711936863793621977701743161 : Int) * 1099511627776 ≤ (984773188040 : Int) * 21041648043499991531823979239556229664400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082F03LogArgument / pow2z q11EdgeS005G024082F03LogK)) = N3.frac (984773188040) 1099511627776 := root129_rup_cert (984773188040 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082F03LogUp = N3.frac (123096648505) (137438953472) := by simp only [q11EdgeS005G024082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (984773188040 : Int) * 137438953472 = (123096648505 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082F03LogArgument / pow2z q11EdgeS005G024082F03LogK)) = q11EdgeS005G024082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082F03LogY_exact : logCoordinate q11EdgeS005G024082F03LogDown = q11EdgeS005G024082F03LogY := by
  have hBridge1 : q11EdgeS005G024082F03LogDown = N3.frac (984773188039) (1099511627776) := by simp only [q11EdgeS005G024082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((984773188039 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-114738439737 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082F03LogDown - (1 : Rat)) = N3.frac (-114738439737) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((984773188039 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2084284815815 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082F03LogDown + (1 : Rat)) = N3.frac (2084284815815) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-114738439737 : Int) * 1099511627776 * (2084284815815 : Int) = (-114738439737 : Int) * 1099511627776 * (2084284815815 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082F03LogDown - (1 : Rat)) / (q11EdgeS005G024082F03LogDown + (1 : Rat))) = N3.frac (-114738439737) (2084284815815) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082F03LogDown = ((q11EdgeS005G024082F03LogDown - (1 : Rat)) / (q11EdgeS005G024082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082F03LogDown = N3.frac (-114738439737) (2084284815815) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-114738439737 : Int) * 2084284815815 = (-114738439737 : Int) * 2084284815815 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082F03LogDown = q11EdgeS005G024082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082F03LogH0 : Rat := ((119261604583604452432573229627512509463027217502481912695369239355873264273440256589105764986313531962715735791356663320667868 : Rat) / 119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125)
def q11EdgeS005G024082F03LogH1 : Rat := ((27475012216213219680969520730539886526705525034361844345329015441606156671055555779751344069236845741 : Rat) / 82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375)
def q11EdgeS005G024082F03LogH2 : Rat := ((1265331672368421401300455091832805205274238390365015647770873493460849381088 : Rat) / 6312961099088671081901496412141342713839123102304284895431341520022885828125)
def q11EdgeS005G024082F03LogH3 : Rat := ((208087457008347800387810604469744259279117054919127 : Rat) / 1453178567126704101348555565198413437540172745998125)
def q11EdgeS005G024082F03LogH4 : Rat := ((47905159313786183840918996 : Rat) / 430080076150259878937308275)
def q11EdgeS005G024082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082F03LogP1 : Rat := ((13164909553281180629169 : Rat) / 4344243193436968474114225)
def q11EdgeS005G024082F03LogP2 : Rat := ((173314843546074094911210099649133874693630561 : Rat) / 18872448923723429887643578768810564123898347350625)
def q11EdgeS005G024082F03LogP3 : Rat := ((2281674239525144024495030440707990772140572569793915081258826433809 : Rat) / 81986507780372351713006446910926528751157442887068635005601837922375140625)
def q11EdgeS005G024082F03LogP4 : Rat := ((30038034993400141350003871854505281206421350278086004206621651591237140854569983153174721 : Rat) / 356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625)
def q11EdgeS005G024082F03LogP5 : Rat := ((395448013846407926388660979671732024372003645015988469969458322666026543395096924192847608962961111550566036849 : Rat) / 1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625)
def q11EdgeS005G024082F03LogP6 : Rat := ((5206037335312644306185968126631316064002557141718693473053532459351791223075037307600423936003976748797488150033817869896284658248481 : Rat) / 6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625)
theorem q11EdgeS005G024082F03LogH6_exact : hsum (q11EdgeS005G024082F03LogY ^ 2) 6 0 = q11EdgeS005G024082F03LogH6 := by
  have hBridge1 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge8 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082F03LogH5_exact : hsum (q11EdgeS005G024082F03LogY ^ 2) 5 1 = q11EdgeS005G024082F03LogH5 := by
  have hBridge1 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge8 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13164909553281180629169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4344243193436968474114225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH6)) = q11EdgeS005G024082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 5 0 q11EdgeS005G024082F03LogH6 q11EdgeS005G024082F03LogH5 q11EdgeS005G024082F03LogH6_exact hBridge32
theorem q11EdgeS005G024082F03LogH4_exact : hsum (q11EdgeS005G024082F03LogY ^ 2) 4 2 = q11EdgeS005G024082F03LogH4 := by
  have hBridge1 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge8 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F03LogH4 = N3.frac (47905159313786183840918996) (430080076150259878937308275) := by simp only [q11EdgeS005G024082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (47786675127806653215256475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13164909553281180629169 : Int) * (1 : Int) * (47786675127806653215256475 : Int) = (13164909553281180629169 : Int) * 4344243193436968474114225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH5) = N3.frac (13164909553281180629169) (47786675127806653215256475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47786675127806653215256475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (430080076150259878937308275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 47786675127806653215256475 + (13164909553281180629169 : Int) * 9) * (430080076150259878937308275 : Int) = (47905159313786183840918996 : Int) * 9 * 47786675127806653215256475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH5)) = N3.frac (47905159313786183840918996) (430080076150259878937308275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (430080076150259878937308275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (430080076150259878937308275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (47905159313786183840918996 : Int) * 430080076150259878937308275 = (47905159313786183840918996 : Int) * 430080076150259878937308275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH5)) = q11EdgeS005G024082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 4 1 q11EdgeS005G024082F03LogH5 q11EdgeS005G024082F03LogH4 q11EdgeS005G024082F03LogH5_exact hBridge32
theorem q11EdgeS005G024082F03LogH3_exact : hsum (q11EdgeS005G024082F03LogY ^ 2) 3 3 = q11EdgeS005G024082F03LogH3 := by
  have hBridge1 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge8 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F03LogH3 = N3.frac (208087457008347800387810604469744259279117054919127) (1453178567126704101348555565198413437540172745998125) := by simp only [q11EdgeS005G024082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F03LogH4 = N3.frac (47905159313786183840918996) (430080076150259878937308275) := by simp only [q11EdgeS005G024082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (430080076150259878937308275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (207596938160957728764079366456916205362881820856875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13164909553281180629169 : Int) * (47905159313786183840918996 : Int) * (207596938160957728764079366456916205362881820856875 : Int) = (70074121055724517675891144689721988033604866036 : Int) * 4344243193436968474114225 * 430080076150259878937308275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH4) = N3.frac (70074121055724517675891144689721988033604866036) (207596938160957728764079366456916205362881820856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (207596938160957728764079366456916205362881820856875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1453178567126704101348555565198413437540172745998125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 207596938160957728764079366456916205362881820856875 + (70074121055724517675891144689721988033604866036 : Int) * 7) * (1453178567126704101348555565198413437540172745998125 : Int) = (208087457008347800387810604469744259279117054919127 : Int) * 7 * 207596938160957728764079366456916205362881820856875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH4)) = N3.frac (208087457008347800387810604469744259279117054919127) (1453178567126704101348555565198413437540172745998125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1453178567126704101348555565198413437540172745998125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1453178567126704101348555565198413437540172745998125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (208087457008347800387810604469744259279117054919127 : Int) * 1453178567126704101348555565198413437540172745998125 = (208087457008347800387810604469744259279117054919127 : Int) * 1453178567126704101348555565198413437540172745998125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH4)) = q11EdgeS005G024082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 3 2 q11EdgeS005G024082F03LogH4 q11EdgeS005G024082F03LogH3 q11EdgeS005G024082F03LogH4_exact hBridge32
theorem q11EdgeS005G024082F03LogH2_exact : hsum (q11EdgeS005G024082F03LogY ^ 2) 2 4 = q11EdgeS005G024082F03LogH2 := by
  have hBridge1 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge8 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F03LogH2 = N3.frac (1265331672368421401300455091832805205274238390365015647770873493460849381088) (6312961099088671081901496412141342713839123102304284895431341520022885828125) := by simp only [q11EdgeS005G024082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F03LogH3 = N3.frac (208087457008347800387810604469744259279117054919127) (1453178567126704101348555565198413437540172745998125) := by simp only [q11EdgeS005G024082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1453178567126704101348555565198413437540172745998125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6312961099088671081901496412141342713839123102304284895431341520022885828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13164909553281180629169 : Int) * (208087457008347800387810604469744259279117054919127 : Int) * (6312961099088671081901496412141342713839123102304284895431341520022885828125 : Int) = (2739452550687184920155809404536662506413769904158668684605189456272215463 : Int) * 4344243193436968474114225 * 1453178567126704101348555565198413437540172745998125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH3) = N3.frac (2739452550687184920155809404536662506413769904158668684605189456272215463) (6312961099088671081901496412141342713839123102304284895431341520022885828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6312961099088671081901496412141342713839123102304284895431341520022885828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6312961099088671081901496412141342713839123102304284895431341520022885828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6312961099088671081901496412141342713839123102304284895431341520022885828125 + (2739452550687184920155809404536662506413769904158668684605189456272215463 : Int) * 5) * (6312961099088671081901496412141342713839123102304284895431341520022885828125 : Int) = (1265331672368421401300455091832805205274238390365015647770873493460849381088 : Int) * 5 * 6312961099088671081901496412141342713839123102304284895431341520022885828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH3)) = N3.frac (1265331672368421401300455091832805205274238390365015647770873493460849381088) (6312961099088671081901496412141342713839123102304284895431341520022885828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6312961099088671081901496412141342713839123102304284895431341520022885828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6312961099088671081901496412141342713839123102304284895431341520022885828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1265331672368421401300455091832805205274238390365015647770873493460849381088 : Int) * 6312961099088671081901496412141342713839123102304284895431341520022885828125 = (1265331672368421401300455091832805205274238390365015647770873493460849381088 : Int) * 6312961099088671081901496412141342713839123102304284895431341520022885828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH3)) = q11EdgeS005G024082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 2 3 q11EdgeS005G024082F03LogH3 q11EdgeS005G024082F03LogH2 q11EdgeS005G024082F03LogH3_exact hBridge32
theorem q11EdgeS005G024082F03LogH1_exact : hsum (q11EdgeS005G024082F03LogY ^ 2) 1 5 = q11EdgeS005G024082F03LogH1 := by
  have hBridge1 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge8 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F03LogH1 = N3.frac (27475012216213219680969520730539886526705525034361844345329015441606156671055555779751344069236845741) (82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375) := by simp only [q11EdgeS005G024082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F03LogH2 = N3.frac (1265331672368421401300455091832805205274238390365015647770873493460849381088) (6312961099088671081901496412141342713839123102304284895431341520022885828125) := by simp only [q11EdgeS005G024082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6312961099088671081901496412141342713839123102304284895431341520022885828125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (27425038285148322829577758659848779998335833459928577446710645287996284781006085053641621664967578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13164909553281180629169 : Int) * (1265331672368421401300455091832805205274238390365015647770873493460849381088 : Int) * (27425038285148322829577758659848779998335833459928577446710645287996284781006085053641621664967578125 : Int) = (16657977021632283797254023563702176123230524811088966206123384536623963349823575369907468089755872 : Int) * 4344243193436968474114225 * 6312961099088671081901496412141342713839123102304284895431341520022885828125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH2) = N3.frac (16657977021632283797254023563702176123230524811088966206123384536623963349823575369907468089755872) (27425038285148322829577758659848779998335833459928577446710645287996284781006085053641621664967578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (27425038285148322829577758659848779998335833459928577446710645287996284781006085053641621664967578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 27425038285148322829577758659848779998335833459928577446710645287996284781006085053641621664967578125 + (16657977021632283797254023563702176123230524811088966206123384536623963349823575369907468089755872 : Int) * 3) * (82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375 : Int) = (27475012216213219680969520730539886526705525034361844345329015441606156671055555779751344069236845741 : Int) * 3 * 27425038285148322829577758659848779998335833459928577446710645287996284781006085053641621664967578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH2)) = N3.frac (27475012216213219680969520730539886526705525034361844345329015441606156671055555779751344069236845741) (82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (27475012216213219680969520730539886526705525034361844345329015441606156671055555779751344069236845741 : Int) * 82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375 = (27475012216213219680969520730539886526705525034361844345329015441606156671055555779751344069236845741 : Int) * 82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH2)) = q11EdgeS005G024082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 1 4 q11EdgeS005G024082F03LogH2 q11EdgeS005G024082F03LogH1 q11EdgeS005G024082F03LogH2_exact hBridge32
theorem q11EdgeS005G024082F03LogH0_exact : hsum (q11EdgeS005G024082F03LogY ^ 2) 0 6 = q11EdgeS005G024082F03LogH0 := by
  have hBridge1 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge8 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F03LogH0 = N3.frac (119261604583604452432573229627512509463027217502481912695369239355873264273440256589105764986313531962715735791356663320667868) (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125) := by simp only [q11EdgeS005G024082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F03LogH1 = N3.frac (27475012216213219680969520730539886526705525034361844345329015441606156671055555779751344069236845741) (82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375) := by simp only [q11EdgeS005G024082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (13164909553281180629169 : Int) * (27475012216213219680969520730539886526705525034361844345329015441606156671055555779751344069236845741 : Int) * (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 : Int) = (120568683600580852828088016646622104759295716649793274510157110017570754363525366797081407082396500410346558918710459339743 : Int) * 4344243193436968474114225 * 82275114855444968488733275979546339995007500379785732340131935863988854343018255160924864994902734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH1) = N3.frac (120568683600580852828088016646622104759295716649793274510157110017570754363525366797081407082396500410346558918710459339743) (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 + (120568683600580852828088016646622104759295716649793274510157110017570754363525366797081407082396500410346558918710459339743 : Int) * 1) * (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 : Int) = (119261604583604452432573229627512509463027217502481912695369239355873264273440256589105764986313531962715735791356663320667868 : Int) * 1 * 119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH1)) = N3.frac (119261604583604452432573229627512509463027217502481912695369239355873264273440256589105764986313531962715735791356663320667868) (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (119261604583604452432573229627512509463027217502481912695369239355873264273440256589105764986313531962715735791356663320667868 : Int) * 119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 = (119261604583604452432573229627512509463027217502481912695369239355873264273440256589105764986313531962715735791356663320667868 : Int) * 119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082F03LogY ^ 2) * q11EdgeS005G024082F03LogH1)) = q11EdgeS005G024082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 0 5 q11EdgeS005G024082F03LogH1 q11EdgeS005G024082F03LogH0 q11EdgeS005G024082F03LogH1_exact hBridge32
theorem q11EdgeS005G024082F03LogP0_exact : (q11EdgeS005G024082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082F03LogP0 := by
  have hBridge1 : q11EdgeS005G024082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082F03LogP1_exact : (q11EdgeS005G024082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082F03LogP1 := by
  have hBridge1 : q11EdgeS005G024082F03LogP1 = N3.frac (13164909553281180629169) (4344243193436968474114225) := by simp only [q11EdgeS005G024082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge10 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (13164909553281180629169 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 1 * 4344243193436968474114225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F03LogP0 * (q11EdgeS005G024082F03LogY ^ 2)) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13164909553281180629169 : Int) * 4344243193436968474114225 = (13164909553281180629169 : Int) * 4344243193436968474114225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F03LogP0 * (q11EdgeS005G024082F03LogY ^ 2)) = q11EdgeS005G024082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 0 q11EdgeS005G024082F03LogP0 q11EdgeS005G024082F03LogP1 q11EdgeS005G024082F03LogP0_exact hBridge19
theorem q11EdgeS005G024082F03LogP2_exact : (q11EdgeS005G024082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082F03LogP2 := by
  have hBridge1 : q11EdgeS005G024082F03LogP2 = N3.frac (173314843546074094911210099649133874693630561) (18872448923723429887643578768810564123898347350625) := by simp only [q11EdgeS005G024082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F03LogP1 = N3.frac (13164909553281180629169) (4344243193436968474114225) := by simp only [q11EdgeS005G024082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge10 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge9.trans hBridge8
  have hInt11 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18872448923723429887643578768810564123898347350625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13164909553281180629169 : Int) * (13164909553281180629169 : Int) * (18872448923723429887643578768810564123898347350625 : Int) = (173314843546074094911210099649133874693630561 : Int) * 4344243193436968474114225 * 4344243193436968474114225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F03LogP1 * (q11EdgeS005G024082F03LogY ^ 2)) = N3.frac (173314843546074094911210099649133874693630561) (18872448923723429887643578768810564123898347350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18872448923723429887643578768810564123898347350625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18872448923723429887643578768810564123898347350625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (173314843546074094911210099649133874693630561 : Int) * 18872448923723429887643578768810564123898347350625 = (173314843546074094911210099649133874693630561 : Int) * 18872448923723429887643578768810564123898347350625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F03LogP1 * (q11EdgeS005G024082F03LogY ^ 2)) = q11EdgeS005G024082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 1 q11EdgeS005G024082F03LogP1 q11EdgeS005G024082F03LogP2 q11EdgeS005G024082F03LogP1_exact hBridge19
theorem q11EdgeS005G024082F03LogP3_exact : (q11EdgeS005G024082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082F03LogP3 := by
  have hBridge1 : q11EdgeS005G024082F03LogP3 = N3.frac (2281674239525144024495030440707990772140572569793915081258826433809) (81986507780372351713006446910926528751157442887068635005601837922375140625) := by simp only [q11EdgeS005G024082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F03LogP2 = N3.frac (173314843546074094911210099649133874693630561) (18872448923723429887643578768810564123898347350625) := by simp only [q11EdgeS005G024082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge10 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge9.trans hBridge8
  have hInt11 : (18872448923723429887643578768810564123898347350625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (81986507780372351713006446910926528751157442887068635005601837922375140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (173314843546074094911210099649133874693630561 : Int) * (13164909553281180629169 : Int) * (81986507780372351713006446910926528751157442887068635005601837922375140625 : Int) = (2281674239525144024495030440707990772140572569793915081258826433809 : Int) * 18872448923723429887643578768810564123898347350625 * 4344243193436968474114225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F03LogP2 * (q11EdgeS005G024082F03LogY ^ 2)) = N3.frac (2281674239525144024495030440707990772140572569793915081258826433809) (81986507780372351713006446910926528751157442887068635005601837922375140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (81986507780372351713006446910926528751157442887068635005601837922375140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (81986507780372351713006446910926528751157442887068635005601837922375140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2281674239525144024495030440707990772140572569793915081258826433809 : Int) * 81986507780372351713006446910926528751157442887068635005601837922375140625 = (2281674239525144024495030440707990772140572569793915081258826433809 : Int) * 81986507780372351713006446910926528751157442887068635005601837922375140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F03LogP2 * (q11EdgeS005G024082F03LogY ^ 2)) = q11EdgeS005G024082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 2 q11EdgeS005G024082F03LogP2 q11EdgeS005G024082F03LogP3 q11EdgeS005G024082F03LogP2_exact hBridge19
theorem q11EdgeS005G024082F03LogP4_exact : (q11EdgeS005G024082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082F03LogP4 := by
  have hBridge1 : q11EdgeS005G024082F03LogP4 = N3.frac (30038034993400141350003871854505281206421350278086004206621651591237140854569983153174721) (356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625) := by simp only [q11EdgeS005G024082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F03LogP3 = N3.frac (2281674239525144024495030440707990772140572569793915081258826433809) (81986507780372351713006446910926528751157442887068635005601837922375140625) := by simp only [q11EdgeS005G024082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge10 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge9.trans hBridge8
  have hInt11 : (81986507780372351713006446910926528751157442887068635005601837922375140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2281674239525144024495030440707990772140572569793915081258826433809 : Int) * (13164909553281180629169 : Int) * (356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625 : Int) = (30038034993400141350003871854505281206421350278086004206621651591237140854569983153174721 : Int) * 81986507780372351713006446910926528751157442887068635005601837922375140625 * 4344243193436968474114225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F03LogP3 * (q11EdgeS005G024082F03LogY ^ 2)) = N3.frac (30038034993400141350003871854505281206421350278086004206621651591237140854569983153174721) (356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30038034993400141350003871854505281206421350278086004206621651591237140854569983153174721 : Int) * 356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625 = (30038034993400141350003871854505281206421350278086004206621651591237140854569983153174721 : Int) * 356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F03LogP3 * (q11EdgeS005G024082F03LogY ^ 2)) = q11EdgeS005G024082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 3 q11EdgeS005G024082F03LogP3 q11EdgeS005G024082F03LogP4 q11EdgeS005G024082F03LogP3_exact hBridge19
theorem q11EdgeS005G024082F03LogP5_exact : (q11EdgeS005G024082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082F03LogP5 := by
  have hBridge1 : q11EdgeS005G024082F03LogP5 = N3.frac (395448013846407926388660979671732024372003645015988469969458322666026543395096924192847608962961111550566036849) (1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625) := by simp only [q11EdgeS005G024082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F03LogP4 = N3.frac (30038034993400141350003871854505281206421350278086004206621651591237140854569983153174721) (356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625) := by simp only [q11EdgeS005G024082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge10 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge9.trans hBridge8
  have hInt11 : (356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (30038034993400141350003871854505281206421350278086004206621651591237140854569983153174721 : Int) * (13164909553281180629169 : Int) * (1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625 : Int) = (395448013846407926388660979671732024372003645015988469969458322666026543395096924192847608962961111550566036849 : Int) * 356169328378549647137373489088945194783582252726345161645592795948003698454624481216124956687890625 * 4344243193436968474114225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F03LogP4 * (q11EdgeS005G024082F03LogY ^ 2)) = N3.frac (395448013846407926388660979671732024372003645015988469969458322666026543395096924192847608962961111550566036849) (1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (395448013846407926388660979671732024372003645015988469969458322666026543395096924192847608962961111550566036849 : Int) * 1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625 = (395448013846407926388660979671732024372003645015988469969458322666026543395096924192847608962961111550566036849 : Int) * 1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F03LogP4 * (q11EdgeS005G024082F03LogY ^ 2)) = q11EdgeS005G024082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 4 q11EdgeS005G024082F03LogP4 q11EdgeS005G024082F03LogP5 q11EdgeS005G024082F03LogP4_exact hBridge19
theorem q11EdgeS005G024082F03LogP6_exact : (q11EdgeS005G024082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082F03LogP6 := by
  have hBridge1 : q11EdgeS005G024082F03LogP6 = N3.frac (5206037335312644306185968126631316064002557141718693473053532459351791223075037307600423936003976748797488150033817869896284658248481) (6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625) := by simp only [q11EdgeS005G024082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F03LogP5 = N3.frac (395448013846407926388660979671732024372003645015988469969458322666026543395096924192847608962961111550566036849) (1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625) := by simp only [q11EdgeS005G024082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge10 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge9.trans hBridge8
  have hInt11 : (1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (395448013846407926388660979671732024372003645015988469969458322666026543395096924192847608962961111550566036849 : Int) * (13164909553281180629169 : Int) * (6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625 : Int) = (5206037335312644306185968126631316064002557141718693473053532459351791223075037307600423936003976748797488150033817869896284658248481 : Int) * 1547286180519530799736949891050206329328154828387430122348819249946177837910087418471541345184819941068901158862830556640625 * 4344243193436968474114225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F03LogP5 * (q11EdgeS005G024082F03LogY ^ 2)) = N3.frac (5206037335312644306185968126631316064002557141718693473053532459351791223075037307600423936003976748797488150033817869896284658248481) (6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5206037335312644306185968126631316064002557141718693473053532459351791223075037307600423936003976748797488150033817869896284658248481 : Int) * 6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625 = (5206037335312644306185968126631316064002557141718693473053532459351791223075037307600423936003976748797488150033817869896284658248481 : Int) * 6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F03LogP5 * (q11EdgeS005G024082F03LogY ^ 2)) = q11EdgeS005G024082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03LogY ^ 2) 5 q11EdgeS005G024082F03LogP5 q11EdgeS005G024082F03LogP6 q11EdgeS005G024082F03LogP5_exact hBridge19
def q11EdgeS005G024082F03LogPositive : QI := ⟨((731829080561 : Rat) / 274877906944), ((1463658161123 : Rat) / 549755813888)⟩
theorem q11EdgeS005G024082F03LogPositive_exact : logPos q11EdgeS005G024082F03LogArgument q11EdgeS005G024082F03LogK = q11EdgeS005G024082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082F03LogArgument q11EdgeS005G024082F03LogK q11EdgeS005G024082F03LogDown q11EdgeS005G024082F03LogUp q11EdgeS005G024082F03LogY q11EdgeS005G024082F03LogH0 q11EdgeS005G024082F03LogP6 q11EdgeS005G024082F03LogPositive
    q11EdgeS005G024082F03LogDown_exact q11EdgeS005G024082F03LogUp_exact q11EdgeS005G024082F03LogY_exact q11EdgeS005G024082F03LogH0_exact q11EdgeS005G024082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F03LogDown = N3.frac (984773188039) (1099511627776) := by simp only [q11EdgeS005G024082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082F03LogUp = N3.frac (123096648505) (137438953472) := by simp only [q11EdgeS005G024082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082F03LogY = N3.frac (-114738439737) (2084284815815) := by simp only [q11EdgeS005G024082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082F03LogH0 = N3.frac (119261604583604452432573229627512509463027217502481912695369239355873264273440256589105764986313531962715735791356663320667868) (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125) := by simp only [q11EdgeS005G024082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082F03LogP6 = N3.frac (5206037335312644306185968126631316064002557141718693473053532459351791223075037307600423936003976748797488150033817869896284658248481) (6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625) := by simp only [q11EdgeS005G024082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (984773188039 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2084284815815 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-114738439737 : Int) * 1 < (0 : Int) * 2084284815815 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G024082F03LogY) = N3.frac (114738439737) (2084284815815) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114738439737) (2084284815815))
  have hInt18 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-114738439737 : Int) * (119261604583604452432573229627512509463027217502481912695369239355873264273440256589105764986313531962715735791356663320667868 : Int) * (248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875 : Int) = (-13683890430453822443679686563455807024237190624999312587730118708797393229847599970318928986601419816891682781958190519891848479110270716 : Int) * 2084284815815 * 119141035900003871579745141610865887358267921785832119420859082245855693519076731222308683579231135462305389232437952861328125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0) = N3.frac (-13683890430453822443679686563455807024237190624999312587730118708797393229847599970318928986601419816891682781958190519891848479110270716) (248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-13683890430453822443679686563455807024237190624999312587730118708797393229847599970318928986601419816891682781958190519891848479110270716 : Int) * (248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875 : Int) = (-27367780860907644887359373126911614048474381249998625175460237417594786459695199940637857973202839633783365563916381039783696958220541432 : Int) * 1 * 248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0)) = N3.frac (-27367780860907644887359373126911614048474381249998625175460237417594786459695199940637857973202839633783365563916381039783696958220541432) (248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14010119533888994086236292412453207193509329799041185693799068091931796611011264844693625396429571488277372679148212915760916065028988260623357819707279052734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (114738439737 : Int) * (5206037335312644306185968126631316064002557141718693473053532459351791223075037307600423936003976748797488150033817869896284658248481 : Int) * (14010119533888994086236292412453207193509329799041185693799068091931796611011264844693625396429571488277372679148212915760916065028988260623357819707279052734375 : Int) = (597332601066341900779434880212490043026557437618989279664327967462308899331800691947137973856844630784249781319626826177128563700640977190289497 : Int) * 2084284815815 * 6721787458021056161630737419503848468335980894889051554340710904782999737784454404519228365028605925327464831147046992412153982042556292988525390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) = N3.frac (597332601066341900779434880212490043026557437618989279664327967462308899331800691947137973856844630784249781319626826177128563700640977190289497) (14010119533888994086236292412453207193509329799041185693799068091931796611011264844693625396429571488277372679148212915760916065028988260623357819707279052734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2084284815815 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-114738439737 : Int) * (-114738439737 : Int) * (4344243193436968474114225 : Int) = (13164909553281180629169 : Int) * 2084284815815 * 2084284815815 := by decide +kernel
  have hBridge37 : (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) = N3.frac (13164909553281180629169) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G024082F03LogY ^ 2) = (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogY) := pow_two q11EdgeS005G024082F03LogY
  have hBridge39 : (q11EdgeS005G024082F03LogY ^ 2) = N3.frac (13164909553281180629169) (4344243193436968474114225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4344243193436968474114225 - (13164909553281180629169 : Int) * 1) * (4344243193436968474114225 : Int) = (4331078283883687293485056 : Int) * 1 * 4344243193436968474114225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2)) = N3.frac (4331078283883687293485056) (4344243193436968474114225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14010119533888994086236292412453207193509329799041185693799068091931796611011264844693625396429571488277372679148212915760916065028988260623357819707279052734375 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4344243193436968474114225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (13967662896845066447213893434290338972007179337912080703440476133549450607572411076927741783226100238897079126141318997958657457448075124602984359526400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4331078283883687293485056 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (597332601066341900779434880212490043026557437618989279664327967462308899331800691947137973856844630784249781319626826177128563700640977190289497 : Int) * 4344243193436968474114225 * (13967662896845066447213893434290338972007179337912080703440476133549450607572411076927741783226100238897079126141318997958657457448075124602984359526400000000000 : Int) = (597332601066341900779434880212490043026557437618989279664327967462308899331800691947137973856844630784249781319626826177128563700640977190289497 : Int) * 14010119533888994086236292412453207193509329799041185693799068091931796611011264844693625396429571488277372679148212915760916065028988260623357819707279052734375 * (4331078283883687293485056 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2))) = N3.frac (597332601066341900779434880212490043026557437618989279664327967462308899331800691947137973856844630784249781319626826177128563700640977190289497) (13967662896845066447213893434290338972007179337912080703440476133549450607572411076927741783226100238897079126141318997958657457448075124602984359526400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (13967662896845066447213893434290338972007179337912080703440476133549450607572411076927741783226100238897079126141318997958657457448075124602984359526400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (6983831448422533223606946717145169486003589668956040351720238066774725303786205538463870891613050119448539563070659498979328728724037562301492179763200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (597332601066341900779434880212490043026557437618989279664327967462308899331800691947137973856844630784249781319626826177128563700640977190289497 : Int) * (6983831448422533223606946717145169486003589668956040351720238066774725303786205538463870891613050119448539563070659498979328728724037562301492179763200000000000 : Int) = (597332601066341900779434880212490043026557437618989279664327967462308899331800691947137973856844630784249781319626826177128563700640977190289497 : Int) * 1 * 13967662896845066447213893434290338972007179337912080703440476133549450607572411076927741783226100238897079126141318997958657457448075124602984359526400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2)))) = N3.frac (597332601066341900779434880212490043026557437618989279664327967462308899331800691947137973856844630784249781319626826177128563700640977190289497) (6983831448422533223606946717145169486003589668956040351720238066774725303786205538463870891613050119448539563070659498979328728724037562301492179763200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G024082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G024082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G024082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G024082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((123096648505 : Int) * 1099511627776 - (984773188039 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G024082F03LogUp - q11EdgeS005G024082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (984773188039 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (984773188039 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (984773188039 : Int) = (1 : Int) * 1099511627776 * (984773188039 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082F03LogUp - q11EdgeS005G024082F03LogDown) / q11EdgeS005G024082F03LogDown) = N3.frac (1) (984773188039) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (6983831448422533223606946717145169486003589668956040351720238066774725303786205538463870891613050119448539563070659498979328728724037562301492179763200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (107551004305707011643546979444035610084455280901923021416491666228330769678307565292343611730840971839507509271288156284281662422350178459442979568353280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-27367780860907644887359373126911614048474381249998625175460237417594786459695199940637857973202839633783365563916381039783696958220541432 : Int) * 6983831448422533223606946717145169486003589668956040351720238066774725303786205538463870891613050119448539563070659498979328728724037562301492179763200000000000 - (597332601066341900779434880212490043026557437618989279664327967462308899331800691947137973856844630784249781319626826177128563700640977190289497 : Int) * 248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875) * (107551004305707011643546979444035610084455280901923021416491666228330769678307565292343611730840971839507509271288156284281662422350178459442979568353280000000000 : Int) = (-11853200136476479662720631892989772745397711239740240197769632294034129040191501279611997451431371885912290240754243736883756154210738119061129642151553382542273 : Int) * 248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875 * 6983831448422533223606946717145169486003589668956040351720238066774725303786205538463870891613050119448539563070659498979328728724037562301492179763200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2))))) = N3.frac (-11853200136476479662720631892989772745397711239740240197769632294034129040191501279611997451431371885912290240754243736883756154210738119061129642151553382542273) (107551004305707011643546979444035610084455280901923021416491666228330769678307565292343611730840971839507509271288156284281662422350178459442979568353280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G024082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (107551004305707011643546979444035610084455280901923021416491666228330769678307565292343611730840971839507509271288156284281662422350178459442979568353280000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-11853200136476479662720631892989772745397711239740240197769632294034129040191501279611997451431371885912290240754243736883756154210738119061129642151553382542273 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 107551004305707011643546979444035610084455280901923021416491666228330769678307565292343611730840971839507509271288156284281662422350178459442979568353280000000000) * (5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000 : Int) = (13981518626322701854558556234296121656139955138134261052540104086627562602055680260564949589824759652196294722328651465905198527340011546983667121457377443356409808743523 : Int) * 107551004305707011643546979444035610084455280901923021416491666228330769678307565292343611730840971839507509271288156284281662422350178459442979568353280000000000 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2))))) + ((q11EdgeS005G024082F03LogK : Rat) * L2.lo)) = N3.frac (13981518626322701854558556234296121656139955138134261052540104086627562602055680260564949589824759652196294722328651465905198527340011546983667121457377443356409808743523) (5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6983831448422533223606946717145169486003589668956040351720238066774725303786205538463870891613050119448539563070659498979328728724037562301492179763200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-27367780860907644887359373126911614048474381249998625175460237417594786459695199940637857973202839633783365563916381039783696958220541432 : Int) * 6983831448422533223606946717145169486003589668956040351720238066774725303786205538463870891613050119448539563070659498979328728724037562301492179763200000000000 + (597332601066341900779434880212490043026557437618989279664327967462308899331800691947137973856844630784249781319626826177128563700640977190289497 : Int) * 248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875) * (537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000 : Int) = (-59266000682382306324382595248296143694017003475234574899002768145821576894450517202489490159850299570313477249698077909952457548522459317506838312047279608128827 : Int) * 248323852066847872233376015567044698435193992276805924903616356707873270713477933924541914373012882136364503071613822802988943251904296875 * 6983831448422533223606946717145169486003589668956040351720238066774725303786205538463870891613050119448539563070659498979328728724037562301492179763200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2))))) = N3.frac (-59266000682382306324382595248296143694017003475234574899002768145821576894450517202489490159850299570313477249698077909952457548522459317506838312047279608128827) (537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (984773188039 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-59266000682382306324382595248296143694017003475234574899002768145821576894450517202489490159850299570313477249698077909952457548522459317506838312047279608128827 : Int) * 984773188039 + (1 : Int) * 537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000) * (537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000 : Int) = (-59266000681836236398779342196366781023153006611158112526013554436099944021904732409694895695787038665858656040731735175602186616103706517600775543509679608128827 : Int) * 537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000 * 984773188039 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2))))) + ((q11EdgeS005G024082F03LogUp - q11EdgeS005G024082F03LogDown) / q11EdgeS005G024082F03LogDown)) = N3.frac (-59266000681836236398779342196366781023153006611158112526013554436099944021904732409694895695787038665858656040731735175602186616103706517600775543509679608128827) (537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G024082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-59266000681836236398779342196366781023153006611158112526013554436099944021904732409694895695787038665858656040731735175602186616103706517600775543509679608128827 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000) * (5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000 : Int) = (13981518626328035467029013630338076958256229446497774730904593467995816133377776035105298290556556254437990693008888799358389390038993453266777530790337315170583613346717 : Int) * 537755021528535058217734897220178050422276404509615107082458331141653848391537826461718058654204859197537546356440781421408312111750892297214897841766400000000000 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2))))) + ((q11EdgeS005G024082F03LogUp - q11EdgeS005G024082F03LogDown) / q11EdgeS005G024082F03LogDown)) + ((q11EdgeS005G024082F03LogK : Rat) * L2.hi)) = N3.frac (13981518626328035467029013630338076958256229446497774730904593467995816133377776035105298290556556254437990693008888799358389390038993453266777530790337315170583613346717) (5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2927316322244 : Int) * 5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000 ≤ (13981518626322701854558556234296121656139955138134261052540104086627562602055680260564949589824759652196294722328651465905198527340011546983667121457377443356409808743523 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (13981518626322701854558556234296121656139955138134261052540104086627562602055680260564949589824759652196294722328651465905198527340011546983667121457377443356409808743523 : Int) * 1099511627776 < ((2927316322244 : Int)+1) * 5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2))))) + ((q11EdgeS005G024082F03LogK : Rat) * L2.lo))) = N3.frac (2927316322244) 1099511627776 := root129_rdn_cert (2927316322244 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2927316322246 : Int)-1) * 5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000 < (13981518626328035467029013630338076958256229446497774730904593467995816133377776035105298290556556254437990693008888799358389390038993453266777530790337315170583613346717 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (13981518626328035467029013630338076958256229446497774730904593467995816133377776035105298290556556254437990693008888799358389390038993453266777530790337315170583613346717 : Int) * 1099511627776 ≤ (2927316322246 : Int) * 5251513882114600177907567355665801273655043012789210030102132140055213363198611586540215416544969328100952601137117006068440547966317307589989236736000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2))))) + ((q11EdgeS005G024082F03LogUp - q11EdgeS005G024082F03LogDown) / q11EdgeS005G024082F03LogDown)) + ((q11EdgeS005G024082F03LogK : Rat) * L2.hi))) = N3.frac (2927316322246) 1099511627776 := root129_rup_cert (2927316322246 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G024082F03LogPositive.lo = N3.frac (731829080561) (274877906944) := by simp only [q11EdgeS005G024082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G024082F03LogPositive.hi = N3.frac (1463658161123) (549755813888) := by simp only [q11EdgeS005G024082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2927316322244 : Int) * 274877906944 = (731829080561 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2))))) + ((q11EdgeS005G024082F03LogK : Rat) * L2.lo))) = q11EdgeS005G024082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2927316322246 : Int) * 549755813888 = (1463658161123 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G024082F03LogY * q11EdgeS005G024082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F03LogY) * q11EdgeS005G024082F03LogP6) / ((1 : Rat) - (q11EdgeS005G024082F03LogY ^ 2))))) + ((q11EdgeS005G024082F03LogUp - q11EdgeS005G024082F03LogDown) / q11EdgeS005G024082F03LogDown)) + ((q11EdgeS005G024082F03LogK : Rat) * L2.hi))) = q11EdgeS005G024082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G024082F03LogValue : QI := ⟨((731829080561 : Rat) / 274877906944), ((1463658161123 : Rat) / 549755813888)⟩
theorem q11EdgeS005G024082F03LogValue_exact : logI q11EdgeS005G024082F03LogArgument = q11EdgeS005G024082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082F03LogArgument q11EdgeS005G024082F03LogK q11EdgeS005G024082F03LogPositive q11EdgeS005G024082F03LogValue q11EdgeS005G024082F03LogK_exact q11EdgeS005G024082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F03LogArgument = N3.frac (18845867839813066901711936863793621977701743161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (18845867839813066901711936863793621977701743161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F03LogPositive.lo = N3.frac (731829080561) (274877906944) := by simp only [q11EdgeS005G024082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082F03LogPositive.hi = N3.frac (1463658161123) (549755813888) := by simp only [q11EdgeS005G024082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082F03LogValue.lo = N3.frac (731829080561) (274877906944) := by simp only [q11EdgeS005G024082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082F03LogValue.hi = N3.frac (1463658161123) (549755813888) := by simp only [q11EdgeS005G024082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (731829080561 : Int) * 274877906944 = (731829080561 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082F03LogPositive.lo = q11EdgeS005G024082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1463658161123 : Int) * 549755813888 = (1463658161123 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082F03LogPositive.hi = q11EdgeS005G024082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082F03AtanMagnitude : Rat := ((134261316018092887126869 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082F03AtanReduced : Rat := ((28631571051950000000000 : Rat) / 134261316018092887126869)
def q11EdgeS005G024082F03AtanRatio : Rat := ((-19735031810292887126869 : Rat) / 565676835124321548507476)
def q11EdgeS005G024082F03AtanDown : Rat := ((-38359175421 : Rat) / 1099511627776)
def q11EdgeS005G024082F03AtanUp : Rat := ((-9589793855 : Rat) / 274877906944)
def q11EdgeS005G024082F03AtanIndex : Nat := 1
theorem q11EdgeS005G024082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082F03AtanArgument = q11EdgeS005G024082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082F03AtanArgument = N3.frac (134261316018092887126869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 28631571051950000000000 ≤ (134261316018092887126869 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G024082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082F03AtanMagnitude = N3.frac (134261316018092887126869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (134261316018092887126869 : Int) * 28631571051950000000000 = (134261316018092887126869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082F03AtanArgument = q11EdgeS005G024082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082F03AtanMagnitude = q11EdgeS005G024082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G024082F03AtanMagnitude = N3.frac (134261316018092887126869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 28631571051950000000000 < (134261316018092887126869 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (134261316018092887126869 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (134261316018092887126869 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 28631571051950000000000 * (134261316018092887126869 : Int) = (28631571051950000000000 : Int) * 1 * (134261316018092887126869 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G024082F03AtanMagnitude) = N3.frac (28631571051950000000000) (134261316018092887126869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G024082F03AtanReduced = N3.frac (28631571051950000000000) (134261316018092887126869) := by simp only [q11EdgeS005G024082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (134261316018092887126869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (134261316018092887126869 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (28631571051950000000000 : Int) * 134261316018092887126869 = (28631571051950000000000 : Int) * 134261316018092887126869 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G024082F03AtanMagnitude) = q11EdgeS005G024082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G024082F03AtanIndex_exact : atIdx q11EdgeS005G024082F03AtanReduced = q11EdgeS005G024082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G024082F03AtanReduced = N3.frac (28631571051950000000000) (134261316018092887126869) := by simp only [q11EdgeS005G024082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (134261316018092887126869 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 134261316018092887126869 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (134261316018092887126869 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (28631571051950000000000 : Int) * 8 < (3 : Int) * 134261316018092887126869 := by decide +kernel
  have hBridge25 : q11EdgeS005G024082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G024082F03AtanIndex]
theorem q11EdgeS005G024082F03AtanRatio_exact : (q11EdgeS005G024082F03AtanReduced - (q11EdgeS005G024082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082F03AtanReduced * ((q11EdgeS005G024082F03AtanIndex : Rat) / 4)) = q11EdgeS005G024082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G024082F03AtanReduced = N3.frac (28631571051950000000000) (134261316018092887126869) := by simp only [q11EdgeS005G024082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G024082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G024082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G024082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (134261316018092887126869 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (537045264072371548507476 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((28631571051950000000000 : Int) * 4 - (1 : Int) * 134261316018092887126869) * (537045264072371548507476 : Int) = (-19735031810292887126869 : Int) * 134261316018092887126869 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082F03AtanReduced - ((q11EdgeS005G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-19735031810292887126869) (537045264072371548507476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (134261316018092887126869 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (134261316018092887126869 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28631571051950000000000 : Int) * (1 : Int) * (134261316018092887126869 : Int) = (7157892762987500000000 : Int) * 134261316018092887126869 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F03AtanReduced * ((q11EdgeS005G024082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7157892762987500000000) (134261316018092887126869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (134261316018092887126869 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (134261316018092887126869 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 134261316018092887126869 + (7157892762987500000000 : Int) * 1) * (134261316018092887126869 : Int) = (141419208781080387126869 : Int) * 1 * 134261316018092887126869 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082F03AtanReduced * ((q11EdgeS005G024082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (141419208781080387126869) (134261316018092887126869) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (537045264072371548507476 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (134261316018092887126869 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (565676835124321548507476 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (141419208781080387126869 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-19735031810292887126869 : Int) * 134261316018092887126869 * (565676835124321548507476 : Int) = (-19735031810292887126869 : Int) * 537045264072371548507476 * (141419208781080387126869 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082F03AtanReduced - ((q11EdgeS005G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082F03AtanReduced * ((q11EdgeS005G024082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-19735031810292887126869) (565676835124321548507476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082F03AtanRatio = N3.frac (-19735031810292887126869) (565676835124321548507476) := by simp only [q11EdgeS005G024082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (565676835124321548507476 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (565676835124321548507476 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-19735031810292887126869 : Int) * 565676835124321548507476 = (-19735031810292887126869 : Int) * 565676835124321548507476 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082F03AtanReduced - ((q11EdgeS005G024082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082F03AtanReduced * ((q11EdgeS005G024082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082F03AtanDown_exact : rdn q11EdgeS005G024082F03AtanRatio = q11EdgeS005G024082F03AtanDown := by
  have hBridge1 : q11EdgeS005G024082F03AtanRatio = N3.frac (-19735031810292887126869) (565676835124321548507476) := by simp only [q11EdgeS005G024082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (565676835124321548507476 : Nat) := by decide +kernel
  have hInt3 : (-38359175421 : Int) * 565676835124321548507476 ≤ (-19735031810292887126869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-19735031810292887126869 : Int) * 1099511627776 < ((-38359175421 : Int)+1) * 565676835124321548507476 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082F03AtanRatio) = N3.frac (-38359175421) 1099511627776 := root129_rdn_cert (-38359175421 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-38359175421 : Int) * 1099511627776 = (-38359175421 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082F03AtanRatio) = q11EdgeS005G024082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082F03AtanUp_exact : rup q11EdgeS005G024082F03AtanRatio = q11EdgeS005G024082F03AtanUp := by
  have hBridge1 : q11EdgeS005G024082F03AtanRatio = N3.frac (-19735031810292887126869) (565676835124321548507476) := by simp only [q11EdgeS005G024082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (565676835124321548507476 : Nat) := by decide +kernel
  have hInt3 : ((-38359175420 : Int)-1) * 565676835124321548507476 < (-19735031810292887126869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-19735031810292887126869 : Int) * 1099511627776 ≤ (-38359175420 : Int) * 565676835124321548507476 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082F03AtanRatio) = N3.frac (-38359175420) 1099511627776 := root129_rup_cert (-38359175420 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082F03AtanUp = N3.frac (-9589793855) (274877906944) := by simp only [q11EdgeS005G024082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-38359175420 : Int) * 274877906944 = (-9589793855 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082F03AtanRatio) = q11EdgeS005G024082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082F03AtanH0 : Rat := ((141966164631836425837819174092533203633196279172860246110830374396097903630594526093118177536209882975537722462138007237811 : Rat) / (55 * 2 ^ 400))
def q11EdgeS005G024082F03AtanH1 : Rat := ((117393568576795139954418384977236053996167918120600298333199742552525683793083701539083117765974127 : Rat) / (165 * 2 ^ 320))
def q11EdgeS005G024082F03AtanH2 : Rat := ((19418436969213220750231415369234052818483620824608147610893151254573878211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS005G024082F03AtanH3 : Rat := ((16061314156580488751327849190388895551688890764855 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G024082F03AtanH4 : Rat := ((13284941178710109467022767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082F03AtanP1 : Rat := ((1471426338979050527241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082F03AtanP2 : Rat := ((2165095471041291708988927681806880083072081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082F03AtanP3 : Rat := ((3185778502494410768597417436355218369744133764742360782057058521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082F03AtanP4 : Rat := ((4687638398723512825245259631284436620117483848696688083654872306806730335530641670561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082F03AtanP5 : Rat := ((6897514607491357196732078544060085749477527320225584409089320753255064337621022608192358198691792078252201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082F03AtanP6 : Rat := ((10149184666955530399754340331025904887099554039904128764124033409645749814397030934888929040081649268736373628541902518818707441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082F03AtanH6_exact : hsum (-q11EdgeS005G024082F03AtanDown ^ 2) 6 0 = q11EdgeS005G024082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge8 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (-1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082F03AtanH5_exact : hsum (-q11EdgeS005G024082F03AtanDown ^ 2) 5 1 = q11EdgeS005G024082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge8 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (-1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1471426338979050527241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH6)) = q11EdgeS005G024082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F03AtanDown ^ 2) 5 0 q11EdgeS005G024082F03AtanH6 q11EdgeS005G024082F03AtanH5 q11EdgeS005G024082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e02809807ff51854 : q11EdgeS005G024082F03AtanH4 = N3.frac (13284941178710109467022767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanH4_exact : hsum (-q11EdgeS005G024082F03AtanDown ^ 2) 4 2 = q11EdgeS005G024082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge8 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (-1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F03AtanH4 = N3.frac (13284941178710109467022767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e02809807ff51854
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1471426338979050527241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1471426338979050527241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH5) = N3.frac (-1471426338979050527241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1471426338979050527241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284941178710109467022767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH5)) = N3.frac (13284941178710109467022767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284941178710109467022767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284941178710109467022767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH5)) = q11EdgeS005G024082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F03AtanDown ^ 2) 4 1 q11EdgeS005G024082F03AtanH5 q11EdgeS005G024082F03AtanH4 q11EdgeS005G024082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_987c9aff8149cd89 : q11EdgeS005G024082F03AtanH3 = N3.frac (16061314156580488751327849190388895551688890764855) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanH3_exact : hsum (-q11EdgeS005G024082F03AtanDown ^ 2) 3 3 = q11EdgeS005G024082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge8 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (-1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F03AtanH3 = N3.frac (16061314156580488751327849190388895551688890764855) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_987c9aff8149cd89
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F03AtanH4 = N3.frac (13284941178710109467022767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e02809807ff51854
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1471426338979050527241 : Int) * (13284941178710109467022767 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2171979151349049844669138498602523503766743983 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH4) = N3.frac (-2171979151349049844669138498602523503766743983) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2171979151349049844669138498602523503766743983 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16061314156580488751327849190388895551688890764855 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH4)) = N3.frac (16061314156580488751327849190388895551688890764855) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16061314156580488751327849190388895551688890764855 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16061314156580488751327849190388895551688890764855 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH4)) = q11EdgeS005G024082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F03AtanDown ^ 2) 3 2 q11EdgeS005G024082F03AtanH4 q11EdgeS005G024082F03AtanH3 q11EdgeS005G024082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8868601abfc184a6 : q11EdgeS005G024082F03AtanH2 = N3.frac (19418436969213220750231415369234052818483620824608147610893151254573878211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanH2_exact : hsum (-q11EdgeS005G024082F03AtanDown ^ 2) 2 4 = q11EdgeS005G024082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge8 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (-1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F03AtanH2 = N3.frac (19418436969213220750231415369234052818483620824608147610893151254573878211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8868601abfc184a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F03AtanH3 = N3.frac (16061314156580488751327849190388895551688890764855) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_987c9aff8149cd89
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1471426338979050527241 : Int) * (16061314156580488751327849190388895551688890764855 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-3376148669801375036971427787610171123740408204732185688903391928987865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH3) = N3.frac (-3376148669801375036971427787610171123740408204732185688903391928987865) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-3376148669801375036971427787610171123740408204732185688903391928987865 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19418436969213220750231415369234052818483620824608147610893151254573878211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH3)) = N3.frac (19418436969213220750231415369234052818483620824608147610893151254573878211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19418436969213220750231415369234052818483620824608147610893151254573878211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19418436969213220750231415369234052818483620824608147610893151254573878211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH3)) = q11EdgeS005G024082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F03AtanDown ^ 2) 2 3 q11EdgeS005G024082F03AtanH3 q11EdgeS005G024082F03AtanH2 q11EdgeS005G024082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d2903131a4c182d5 : q11EdgeS005G024082F03AtanH1 = N3.frac (117393568576795139954418384977236053996167918120600298333199742552525683793083701539083117765974127) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanH1_exact : hsum (-q11EdgeS005G024082F03AtanDown ^ 2) 1 5 = q11EdgeS005G024082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge8 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (-1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F03AtanH1 = N3.frac (117393568576795139954418384977236053996167918120600298333199742552525683793083701539083117765974127) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2903131a4c182d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F03AtanH2 = N3.frac (19418436969213220750231415369234052818483620824608147610893151254573878211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8868601abfc184a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1471426338979050527241 : Int) * (19418436969213220750231415369234052818483620824608147610893151254573878211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-28572799618304859102602954029770768993610203005201337962515292565467041617176237393265671845851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH2) = N3.frac (-28572799618304859102602954029770768993610203005201337962515292565467041617176237393265671845851) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-28572799618304859102602954029770768993610203005201337962515292565467041617176237393265671845851 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117393568576795139954418384977236053996167918120600298333199742552525683793083701539083117765974127 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH2)) = N3.frac (117393568576795139954418384977236053996167918120600298333199742552525683793083701539083117765974127) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117393568576795139954418384977236053996167918120600298333199742552525683793083701539083117765974127 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117393568576795139954418384977236053996167918120600298333199742552525683793083701539083117765974127 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH2)) = q11EdgeS005G024082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F03AtanDown ^ 2) 1 4 q11EdgeS005G024082F03AtanH2 q11EdgeS005G024082F03AtanH1 q11EdgeS005G024082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a9953f89eb0aa4fc : q11EdgeS005G024082F03AtanH0 = N3.frac (141966164631836425837819174092533203633196279172860246110830374396097903630594526093118177536209882975537722462138007237811) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanH0_exact : hsum (-q11EdgeS005G024082F03AtanDown ^ 2) 0 6 = q11EdgeS005G024082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge8 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (-1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F03AtanH0 = N3.frac (141966164631836425837819174092533203633196279172860246110830374396097903630594526093118177536209882975537722462138007237811) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9953f89eb0aa4fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F03AtanH1 = N3.frac (117393568576795139954418384977236053996167918120600298333199742552525683793083701539083117765974127) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2903131a4c182d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-1471426338979050527241 : Int) * (117393568576795139954418384977236053996167918120600298333199742552525683793083701539083117765974127 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-57578662943546593256380367632449454937539432747047094855890213637715580331739611512316894197697753436951996363104897869 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH1) = N3.frac (-57578662943546593256380367632449454937539432747047094855890213637715580331739611512316894197697753436951996363104897869) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-57578662943546593256380367632449454937539432747047094855890213637715580331739611512316894197697753436951996363104897869 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141966164631836425837819174092533203633196279172860246110830374396097903630594526093118177536209882975537722462138007237811 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH1)) = N3.frac (141966164631836425837819174092533203633196279172860246110830374396097903630594526093118177536209882975537722462138007237811) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141966164631836425837819174092533203633196279172860246110830374396097903630594526093118177536209882975537722462138007237811 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141966164631836425837819174092533203633196279172860246110830374396097903630594526093118177536209882975537722462138007237811 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082F03AtanDown ^ 2)) * q11EdgeS005G024082F03AtanH1)) = q11EdgeS005G024082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F03AtanDown ^ 2) 0 5 q11EdgeS005G024082F03AtanH1 q11EdgeS005G024082F03AtanH0 q11EdgeS005G024082F03AtanH1_exact hBridge33
theorem q11EdgeS005G024082F03AtanP0_exact : (q11EdgeS005G024082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G024082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1fce30b9cbb0c67c : q11EdgeS005G024082F03AtanP1 = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanP1_exact : (q11EdgeS005G024082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G024082F03AtanP1 = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1fce30b9cbb0c67c
  have hBridge2 : q11EdgeS005G024082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge10 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1471426338979050527241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F03AtanP0 * (q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1471426338979050527241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1471426338979050527241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F03AtanP0 * (q11EdgeS005G024082F03AtanDown ^ 2)) = q11EdgeS005G024082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03AtanDown ^ 2) 0 q11EdgeS005G024082F03AtanP0 q11EdgeS005G024082F03AtanP1 q11EdgeS005G024082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc2959ff438f4ac5 : q11EdgeS005G024082F03AtanP2 = N3.frac (2165095471041291708988927681806880083072081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanP2_exact : (q11EdgeS005G024082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G024082F03AtanP2 = N3.frac (2165095471041291708988927681806880083072081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc2959ff438f4ac5
  have hBridge2 : q11EdgeS005G024082F03AtanP1 = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1fce30b9cbb0c67c
  have hBridge3 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge10 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1471426338979050527241 : Int) * (1471426338979050527241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2165095471041291708988927681806880083072081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F03AtanP1 * (q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (2165095471041291708988927681806880083072081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2165095471041291708988927681806880083072081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2165095471041291708988927681806880083072081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F03AtanP1 * (q11EdgeS005G024082F03AtanDown ^ 2)) = q11EdgeS005G024082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03AtanDown ^ 2) 1 q11EdgeS005G024082F03AtanP1 q11EdgeS005G024082F03AtanP2 q11EdgeS005G024082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c38fd7ba25c41ea4 : q11EdgeS005G024082F03AtanP3 = N3.frac (3185778502494410768597417436355218369744133764742360782057058521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanP3_exact : (q11EdgeS005G024082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G024082F03AtanP3 = N3.frac (3185778502494410768597417436355218369744133764742360782057058521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c38fd7ba25c41ea4
  have hBridge2 : q11EdgeS005G024082F03AtanP2 = N3.frac (2165095471041291708988927681806880083072081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc2959ff438f4ac5
  have hBridge3 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge10 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2165095471041291708988927681806880083072081 : Int) * (1471426338979050527241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3185778502494410768597417436355218369744133764742360782057058521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F03AtanP2 * (q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (3185778502494410768597417436355218369744133764742360782057058521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3185778502494410768597417436355218369744133764742360782057058521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3185778502494410768597417436355218369744133764742360782057058521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F03AtanP2 * (q11EdgeS005G024082F03AtanDown ^ 2)) = q11EdgeS005G024082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03AtanDown ^ 2) 2 q11EdgeS005G024082F03AtanP2 q11EdgeS005G024082F03AtanP3 q11EdgeS005G024082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ce5a7f2092af1c0 : q11EdgeS005G024082F03AtanP4 = N3.frac (4687638398723512825245259631284436620117483848696688083654872306806730335530641670561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanP4_exact : (q11EdgeS005G024082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G024082F03AtanP4 = N3.frac (4687638398723512825245259631284436620117483848696688083654872306806730335530641670561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ce5a7f2092af1c0
  have hBridge2 : q11EdgeS005G024082F03AtanP3 = N3.frac (3185778502494410768597417436355218369744133764742360782057058521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c38fd7ba25c41ea4
  have hBridge3 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge10 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3185778502494410768597417436355218369744133764742360782057058521 : Int) * (1471426338979050527241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4687638398723512825245259631284436620117483848696688083654872306806730335530641670561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F03AtanP3 * (q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (4687638398723512825245259631284436620117483848696688083654872306806730335530641670561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4687638398723512825245259631284436620117483848696688083654872306806730335530641670561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4687638398723512825245259631284436620117483848696688083654872306806730335530641670561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F03AtanP3 * (q11EdgeS005G024082F03AtanDown ^ 2)) = q11EdgeS005G024082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03AtanDown ^ 2) 3 q11EdgeS005G024082F03AtanP3 q11EdgeS005G024082F03AtanP4 q11EdgeS005G024082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dde5cd2b03bf3908 : q11EdgeS005G024082F03AtanP5 = N3.frac (6897514607491357196732078544060085749477527320225584409089320753255064337621022608192358198691792078252201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanP5_exact : (q11EdgeS005G024082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G024082F03AtanP5 = N3.frac (6897514607491357196732078544060085749477527320225584409089320753255064337621022608192358198691792078252201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dde5cd2b03bf3908
  have hBridge2 : q11EdgeS005G024082F03AtanP4 = N3.frac (4687638398723512825245259631284436620117483848696688083654872306806730335530641670561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ce5a7f2092af1c0
  have hBridge3 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge10 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4687638398723512825245259631284436620117483848696688083654872306806730335530641670561 : Int) * (1471426338979050527241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6897514607491357196732078544060085749477527320225584409089320753255064337621022608192358198691792078252201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F03AtanP4 * (q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (6897514607491357196732078544060085749477527320225584409089320753255064337621022608192358198691792078252201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6897514607491357196732078544060085749477527320225584409089320753255064337621022608192358198691792078252201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6897514607491357196732078544060085749477527320225584409089320753255064337621022608192358198691792078252201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F03AtanP4 * (q11EdgeS005G024082F03AtanDown ^ 2)) = q11EdgeS005G024082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03AtanDown ^ 2) 4 q11EdgeS005G024082F03AtanP4 q11EdgeS005G024082F03AtanP5 q11EdgeS005G024082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_00d88034f80a8c23 : q11EdgeS005G024082F03AtanP6 = N3.frac (10149184666955530399754340331025904887099554039904128764124033409645749814397030934888929040081649268736373628541902518818707441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanP6_exact : (q11EdgeS005G024082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G024082F03AtanP6 = N3.frac (10149184666955530399754340331025904887099554039904128764124033409645749814397030934888929040081649268736373628541902518818707441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_00d88034f80a8c23
  have hBridge2 : q11EdgeS005G024082F03AtanP5 = N3.frac (6897514607491357196732078544060085749477527320225584409089320753255064337621022608192358198691792078252201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dde5cd2b03bf3908
  have hBridge3 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38359175421 : Int) * (-38359175421 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1471426338979050527241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F03AtanDown ^ 2) = (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanDown) := pow_two q11EdgeS005G024082F03AtanDown
  have hBridge10 : (q11EdgeS005G024082F03AtanDown ^ 2) = N3.frac (1471426338979050527241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6897514607491357196732078544060085749477527320225584409089320753255064337621022608192358198691792078252201 : Int) * (1471426338979050527241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10149184666955530399754340331025904887099554039904128764124033409645749814397030934888929040081649268736373628541902518818707441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F03AtanP5 * (q11EdgeS005G024082F03AtanDown ^ 2)) = N3.frac (10149184666955530399754340331025904887099554039904128764124033409645749814397030934888929040081649268736373628541902518818707441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10149184666955530399754340331025904887099554039904128764124033409645749814397030934888929040081649268736373628541902518818707441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10149184666955530399754340331025904887099554039904128764124033409645749814397030934888929040081649268736373628541902518818707441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F03AtanP5 * (q11EdgeS005G024082F03AtanDown ^ 2)) = q11EdgeS005G024082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F03AtanDown ^ 2) 5 q11EdgeS005G024082F03AtanP5 q11EdgeS005G024082F03AtanP6 q11EdgeS005G024082F03AtanP5_exact hBridge19
def q11EdgeS005G024082F03AtanSeries : QI := ⟨((-85584894150225218797650523876595923734119159929535036104964577858834248572207389764031224740952574951493848946648805188151680915899666900442065757911610509483 : Rat) / (715 * 2 ^ 520)), ((-85584894147993168541350010378972309927686796453889420042412694222139263324702618784881824556837826980776965785345085241529833208259337169302033867079942190933 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS005G024082F03AtanShifted : QI := ⟨((49174614591190015634608802124311004687458487732727992012887571664162331365589513859497970127832158823972453291952654051531999878930069056938233678828446108745772863878735173 : Rat) / (68187713623046875 * 2 ^ 520)), ((49174614591402880535313075712931858087941087234050625013537932713461328158880778617843294029985562301449003709316456003267555009915828653251383523212779311000639504945109691 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G024082F03AtanPositive : QI := ⟨((318466226336541515178543569173820498371256259018837098127537977233723071113892263487055213076361855976117295116046291527053543648175156988131216032003330913499121125723874629 : Rat) / (68187713623046875 * 2 ^ 520)), ((318466226336754380080418079904764222490268573836775597825105787814482463569423804909494904810729930606964614591416604214970540768736519309830161045602818143770552715403451067 : Rat) / (68187713623046875 * 2 ^ 520))⟩
def q11EdgeS005G024082F03AtanValue : QI := ⟨((1496095561519 : Rat) / 1099511627776), ((1496095561521 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_081294ba39d6366d : q11EdgeS005G024082F03AtanSeries.lo = N3.frac (-85584894150225218797650523876595923734119159929535036104964577858834248572207389764031224740952574951493848946648805188151680915899666900442065757911610509483) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3da3cd98dd48bbeb : q11EdgeS005G024082F03AtanSeries.hi = N3.frac (-85584894147993168541350010378972309927686796453889420042412694222139263324702618784881824556837826980776965785345085241529833208259337169302033867079942190933) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanSeries_exact : atser q11EdgeS005G024082F03AtanRatio = q11EdgeS005G024082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082F03AtanRatio q11EdgeS005G024082F03AtanDown q11EdgeS005G024082F03AtanUp q11EdgeS005G024082F03AtanH0 q11EdgeS005G024082F03AtanP6 q11EdgeS005G024082F03AtanSeries
    q11EdgeS005G024082F03AtanDown_exact q11EdgeS005G024082F03AtanUp_exact q11EdgeS005G024082F03AtanH0_exact q11EdgeS005G024082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F03AtanDown = N3.frac (-38359175421) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082F03AtanUp = N3.frac (-9589793855) (274877906944) := by simp only [q11EdgeS005G024082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082F03AtanH0 = N3.frac (141966164631836425837819174092533203633196279172860246110830374396097903630594526093118177536209882975537722462138007237811) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9953f89eb0aa4fc
  have hBridge7 : q11EdgeS005G024082F03AtanP6 = N3.frac (10149184666955530399754340331025904887099554039904128764124033409645749814397030934888929040081649268736373628541902518818707441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_00d88034f80a8c23
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-38359175421 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-38359175421 : Int) * (141966164631836425837819174092533203633196279172860246110830374396097903630594526093118177536209882975537722462138007237811 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (-5445705012959179340090562595092819644432890611716234962882575339435026423256328208928281952995296480532532947727963850346559813043431 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanH0) = N3.frac (-5445705012959179340090562595092819644432890611716234962882575339435026423256328208928281952995296480532532947727963850346559813043431) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G024082F03AtanDown) = N3.frac (38359175421) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-38359175421) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (38359175421 : Int) * (10149184666955530399754340331025904887099554039904128764124033409645749814397030934888929040081649268736373628541902518818707441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (389314355019870652610274996063957894459512993307551709285205728962666070597533900972968058199313124462454927020637131168448552425797007661 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G024082F03AtanDown) * q11EdgeS005G024082F03AtanP6) = N3.frac (389314355019870652610274996063957894459512993307551709285205728962666070597533900972968058199313124462454927020637131168448552425797007661) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (389314355019870652610274996063957894459512993307551709285205728962666070597533900972968058199313124462454927020637131168448552425797007661 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (389314355019870652610274996063957894459512993307551709285205728962666070597533900972968058199313124462454927020637131168448552425797007661 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G024082F03AtanDown) * q11EdgeS005G024082F03AtanP6) / (13 : Rat)) = N3.frac (389314355019870652610274996063957894459512993307551709285205728962666070597533900972968058199313124462454927020637131168448552425797007661) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-5445705012959179340090562595092819644432890611716234962882575339435026423256328208928281952995296480532532947727963850346559813043431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (389314355019870652610274996063957894459512993307551709285205728962666070597533900972968058199313124462454927020637131168448552425797007661 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-85584894150225218797650523876595923734119159929535036104964577858834248572207389764031224740952574951493848946648805188151680915899666900442065757911610509483 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanH0) - (((-q11EdgeS005G024082F03AtanDown) * q11EdgeS005G024082F03AtanP6) / (13 : Rat))) = N3.frac (-85584894150225218797650523876595923734119159929535036104964577858834248572207389764031224740952574951493848946648805188151680915899666900442065757911610509483) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-5445705012959179340090562595092819644432890611716234962882575339435026423256328208928281952995296480532532947727963850346559813043431 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (389314355019870652610274996063957894459512993307551709285205728962666070597533900972968058199313124462454927020637131168448552425797007661 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-85584894150225218754825944824410151946988910362499667714418148595003560550834759578137956975223845844467362544724361497281638943629582471912724991073939666773 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanH0) + (((-q11EdgeS005G024082F03AtanDown) * q11EdgeS005G024082F03AtanP6) / (13 : Rat))) = N3.frac (-85584894150225218754825944824410151946988910362499667714418148595003560550834759578137956975223845844467362544724361497281638943629582471912724991073939666773) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-9589793855 : Int) * 1099511627776 - (-38359175421 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G024082F03AtanUp - q11EdgeS005G024082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-85584894150225218754825944824410151946988910362499667714418148595003560550834759578137956975223845844467362544724361497281638943629582471912724991073939666773 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (-85584894147993168541350010378972309927686796453889420042412694222139263324702618784881824556837826980776965785345085241529833208259337169302033867079942190933 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanH0) + (((-q11EdgeS005G024082F03AtanDown) * q11EdgeS005G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G024082F03AtanUp - q11EdgeS005G024082F03AtanDown)) = N3.frac (-85584894147993168541350010378972309927686796453889420042412694222139263324702618784881824556837826980776965785345085241529833208259337169302033867079942190933) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G024082F03AtanSeries.lo = N3.frac (-85584894150225218797650523876595923734119159929535036104964577858834248572207389764031224740952574951493848946648805188151680915899666900442065757911610509483) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_081294ba39d6366d
  have hBridge53 : q11EdgeS005G024082F03AtanSeries.hi = N3.frac (-85584894147993168541350010378972309927686796453889420042412694222139263324702618784881824556837826980776965785345085241529833208259337169302033867079942190933) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3da3cd98dd48bbeb
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-85584894150225218797650523876595923734119159929535036104964577858834248572207389764031224740952574951493848946648805188151680915899666900442065757911610509483 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-85584894150225218797650523876595923734119159929535036104964577858834248572207389764031224740952574951493848946648805188151680915899666900442065757911610509483 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanH0) - (((-q11EdgeS005G024082F03AtanDown) * q11EdgeS005G024082F03AtanP6) / (13 : Rat))) = q11EdgeS005G024082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-85584894147993168541350010378972309927686796453889420042412694222139263324702618784881824556837826980776965785345085241529833208259337169302033867079942190933 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (-85584894147993168541350010378972309927686796453889420042412694222139263324702618784881824556837826980776965785345085241529833208259337169302033867079942190933 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G024082F03AtanDown * q11EdgeS005G024082F03AtanH0) + (((-q11EdgeS005G024082F03AtanDown) * q11EdgeS005G024082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G024082F03AtanUp - q11EdgeS005G024082F03AtanDown)) = q11EdgeS005G024082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_e41345d716af1ff9 : q11EdgeS005G024082F03AtanShifted.lo = N3.frac (49174614591190015634608802124311004687458487732727992012887571664162331365589513859497970127832158823972453291952654051531999878930069056938233678828446108745772863878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa4f42738dd1be14 : q11EdgeS005G024082F03AtanShifted.hi = N3.frac (49174614591402880535313075712931858087941087234050625013537932713461328158880778617843294029985562301449003709316456003267555009915828653251383523212779311000639504945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanShifted_exact : atanS q11EdgeS005G024082F03AtanReduced = q11EdgeS005G024082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082F03AtanReduced q11EdgeS005G024082F03AtanRatio q11EdgeS005G024082F03AtanIndex q11EdgeS005G024082F03AtanSeries q11EdgeS005G024082F03AtanShifted
    q11EdgeS005G024082F03AtanIndex_exact q11EdgeS005G024082F03AtanRatio_exact q11EdgeS005G024082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082F03AtanSeries.lo = N3.frac (-85584894150225218797650523876595923734119159929535036104964577858834248572207389764031224740952574951493848946648805188151680915899666900442065757911610509483) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_081294ba39d6366d
  have hBridge9 : q11EdgeS005G024082F03AtanSeries.hi = N3.frac (-85584894147993168541350010378972309927686796453889420042412694222139263324702618784881824556837826980776965785345085241529833208259337169302033867079942190933) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3da3cd98dd48bbeb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-85584894150225218797650523876595923734119159929535036104964577858834248572207389764031224740952574951493848946648805188151680915899666900442065757911610509483 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (49174614591190015634608802124311004687458487732727992012887571664162331365589513859497970127832158823972453291952654051531999878930069056938233678828446108745772863878735173 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G024082F03AtanSeries.lo) = N3.frac (49174614591190015634608802124311004687458487732727992012887571664162331365589513859497970127832158823972453291952654051531999878930069056938233678828446108745772863878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (-85584894147993168541350010378972309927686796453889420042412694222139263324702618784881824556837826980776965785345085241529833208259337169302033867079942190933 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (49174614591402880535313075712931858087941087234050625013537932713461328158880778617843294029985562301449003709316456003267555009915828653251383523212779311000639504945109691 : Int) * 1000000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G024082F03AtanSeries.hi) = N3.frac (49174614591402880535313075712931858087941087234050625013537932713461328158880778617843294029985562301449003709316456003267555009915828653251383523212779311000639504945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082F03AtanShifted.lo = N3.frac (49174614591190015634608802124311004687458487732727992012887571664162331365589513859497970127832158823972453291952654051531999878930069056938233678828446108745772863878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e41345d716af1ff9
  have hBridge21 : q11EdgeS005G024082F03AtanShifted.hi = N3.frac (49174614591402880535313075712931858087941087234050625013537932713461328158880778617843294029985562301449003709316456003267555009915828653251383523212779311000639504945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa4f42738dd1be14
  have hInt22 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (49174614591190015634608802124311004687458487732727992012887571664162331365589513859497970127832158823972453291952654051531999878930069056938233678828446108745772863878735173 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (49174614591190015634608802124311004687458487732727992012887571664162331365589513859497970127832158823972453291952654051531999878930069056938233678828446108745772863878735173 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G024082F03AtanSeries.lo) = q11EdgeS005G024082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (49174614591402880535313075712931858087941087234050625013537932713461328158880778617843294029985562301449003709316456003267555009915828653251383523212779311000639504945109691 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (49174614591402880535313075712931858087941087234050625013537932713461328158880778617843294029985562301449003709316456003267555009915828653251383523212779311000639504945109691 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G024082F03AtanSeries.hi) = q11EdgeS005G024082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e518e598a8e7ae41 : q11EdgeS005G024082F03AtanPositive.lo = N3.frac (318466226336541515178543569173820498371256259018837098127537977233723071113892263487055213076361855976117295116046291527053543648175156988131216032003330913499121125723874629) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a695363a599bf72e : q11EdgeS005G024082F03AtanPositive.hi = N3.frac (318466226336754380080418079904764222490268573836775597825105787814482463569423804909494904810729930606964614591416604214970540768736519309830161045602818143770552715403451067) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F03AtanPositive_exact : atanP q11EdgeS005G024082F03AtanMagnitude = q11EdgeS005G024082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082F03AtanMagnitude q11EdgeS005G024082F03AtanReduced q11EdgeS005G024082F03AtanShifted q11EdgeS005G024082F03AtanPositive
    q11EdgeS005G024082F03AtanReduced_exact q11EdgeS005G024082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F03AtanMagnitude = N3.frac (134261316018092887126869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 28631571051950000000000 < (134261316018092887126869 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G024082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G024082F03AtanShifted.lo = N3.frac (49174614591190015634608802124311004687458487732727992012887571664162331365589513859497970127832158823972453291952654051531999878930069056938233678828446108745772863878735173) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e41345d716af1ff9
  have hBridge24 : q11EdgeS005G024082F03AtanShifted.hi = N3.frac (49174614591402880535313075712931858087941087234050625013537932713461328158880778617843294029985562301449003709316456003267555009915828653251383523212779311000639504945109691) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa4f42738dd1be14
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (49174614591402880535313075712931858087941087234050625013537932713461328158880778617843294029985562301449003709316456003267555009915828653251383523212779311000639504945109691 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (318466226336541515178543569173820498371256259018837098127537977233723071113892263487055213076361855976117295116046291527053543648175156988131216032003330913499121125723874629 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082F03AtanShifted.hi) = N3.frac (318466226336541515178543569173820498371256259018837098127537977233723071113892263487055213076361855976117295116046291527053543648175156988131216032003330913499121125723874629) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) - (49174614591190015634608802124311004687458487732727992012887571664162331365589513859497970127832158823972453291952654051531999878930069056938233678828446108745772863878735173 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) = (318466226336754380080418079904764222490268573836775597825105787814482463569423804909494904810729930606964614591416604214970540768736519309830161045602818143770552715403451067 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082F03AtanShifted.lo) = N3.frac (318466226336754380080418079904764222490268573836775597825105787814482463569423804909494904810729930606964614591416604214970540768736519309830161045602818143770552715403451067) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G024082F03AtanPositive.lo = N3.frac (318466226336541515178543569173820498371256259018837098127537977233723071113892263487055213076361855976117295116046291527053543648175156988131216032003330913499121125723874629) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e518e598a8e7ae41
  have hBridge46 : q11EdgeS005G024082F03AtanPositive.hi = N3.frac (318466226336754380080418079904764222490268573836775597825105787814482463569423804909494904810729930606964614591416604214970540768736519309830161045602818143770552715403451067) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a695363a599bf72e
  have hInt47 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (318466226336541515178543569173820498371256259018837098127537977233723071113892263487055213076361855976117295116046291527053543648175156988131216032003330913499121125723874629 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (318466226336541515178543569173820498371256259018837098127537977233723071113892263487055213076361855976117295116046291527053543648175156988131216032003330913499121125723874629 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082F03AtanShifted.hi) = q11EdgeS005G024082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (318466226336754380080418079904764222490268573836775597825105787814482463569423804909494904810729930606964614591416604214970540768736519309830161045602818143770552715403451067 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) = (318466226336754380080418079904764222490268573836775597825105787814482463569423804909494904810729930606964614591416604214970540768736519309830161045602818143770552715403451067 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082F03AtanShifted.lo) = q11EdgeS005G024082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G024082F03AtanValue_exact : atanI q11EdgeS005G024082F03AtanArgument = q11EdgeS005G024082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082F03AtanArgument q11EdgeS005G024082F03AtanMagnitude q11EdgeS005G024082F03AtanPositive q11EdgeS005G024082F03AtanValue
    q11EdgeS005G024082F03AtanMagnitude_exact q11EdgeS005G024082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F03AtanArgument = N3.frac (134261316018092887126869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28631571051950000000000 ≤ (134261316018092887126869 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G024082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F03AtanPositive.lo = N3.frac (318466226336541515178543569173820498371256259018837098127537977233723071113892263487055213076361855976117295116046291527053543648175156988131216032003330913499121125723874629) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e518e598a8e7ae41
  have hBridge10 : q11EdgeS005G024082F03AtanPositive.hi = N3.frac (318466226336754380080418079904764222490268573836775597825105787814482463569423804909494904810729930606964614591416604214970540768736519309830161045602818143770552715403451067) (((68187713623046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a695363a599bf72e
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1496095561519 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) ≤ (318466226336541515178543569173820498371256259018837098127537977233723071113892263487055213076361855976117295116046291527053543648175156988131216032003330913499121125723874629 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 185765017210364071318240299102837491913037526929806746274206012733644803310746546552872331241895881103052026493282599061434698081015925825948715169616424890046939637538095104 rfl
  have hInt13 : (318466226336541515178543569173820498371256259018837098127537977233723071113892263487055213076361855976117295116046291527053543648175156988131216032003330913499121125723874629 : Int) * 1099511627776 < ((1496095561519 : Int)+1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48282411254210072387702764220335847470452379362272386173849320085228763132187684121281480359406266133236371421837946015724335762014879777364274553023959109953060362461904895 rfl
  have hBridge14 : (rdn q11EdgeS005G024082F03AtanPositive.lo) = N3.frac (1496095561519) 1099511627776 := root129_rdn_cert (1496095561519 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1496095561521 : Int)-1) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) < (318466226336754380080418079904764222490268573836775597825105787814482463569423804909494904810729930606964614591416604214970540768736519309830161045602818143770552715403451067 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 185765023502211735075810914526365967390872507769794733617346184897070041564848227925412859730580272357482472455885444790604069461306717947326386921643530368465351245134036991 rfl
  have hInt17 : (318466226336754380080418079904764222490268573836775597825105787814482463569423804909494904810729930606964614591416604214970540768736519309830161045602818143770552715403451067 : Int) * 1099511627776 ≤ (1496095561521 : Int) * ((68187713623046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48282404962362408630132148796807371992617398522284398830709147921803524878086002748740951870721874878805925459235100286554964381724087655986602800996853631534648754865963008 rfl
  have hBridge18 : (rup q11EdgeS005G024082F03AtanPositive.hi) = N3.frac (1496095561521) 1099511627776 := root129_rup_cert (1496095561521 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G024082F03AtanValue.lo = N3.frac (1496095561519) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G024082F03AtanValue.hi = N3.frac (1496095561521) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1496095561519 : Int) * 1099511627776 = (1496095561519 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G024082F03AtanPositive.lo) = q11EdgeS005G024082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1496095561521 : Int) * 1099511627776 = (1496095561521 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G024082F03AtanPositive.hi) = q11EdgeS005G024082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G024082F03 : EV := ⟨⟨((2529381110867 : Rat) / 1099511627776), ((2529381110873 : Rat) / 1099511627776)⟩, ⟨((731829080561 : Rat) / 549755813888), ((1463658161123 : Rat) / 1099511627776)⟩, ⟨((1496095561519 : Rat) / 1099511627776), ((1496095561521 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G024082F03AtU_exact : edge q11EdgeS005G024082F03U q11EdgeS005G024082Y = q11EdgeS005G024082F03 := by
  refine q11Edge082_exact q11EdgeS005G024082F03U q11EdgeS005G024082Y q11EdgeS005G024082F03LogArgument q11EdgeS005G024082F03AtanArgument q11EdgeS005G024082F03LogValue q11EdgeS005G024082F03AtanValue q11EdgeS005G024082F03
    q11EdgeS005G024082F03LogArgument_exact q11EdgeS005G024082F03AtanArgument_exact q11EdgeS005G024082F03LogValue_exact q11EdgeS005G024082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F03U = N3.frac (134261316018092887126869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 36264348921754399405000 ≤ (134261316018092887126869 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G024082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082F03LogValue.lo = N3.frac (731829080561) (274877906944) := by simp only [q11EdgeS005G024082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082F03LogValue.hi = N3.frac (1463658161123) (549755813888) := by simp only [q11EdgeS005G024082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (731829080561 : Int) * (549755813888 : Int) = (731829080561 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.lo) = N3.frac (731829080561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1463658161123 : Int) * (1099511627776 : Int) = (1463658161123 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.hi) = N3.frac (1463658161123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082F03AtanValue.lo = N3.frac (1496095561519) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082F03AtanValue.hi = N3.frac (1496095561521) (1099511627776) := by simp only [q11EdgeS005G024082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((731829080561 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (182073266673 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.lo) - (1 : Rat)) = N3.frac (182073266673) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (134261316018092887126869 : Int) * (182073266673 : Int) * (19936536656597505073740397936640000 : Int) = (24445396395230152730734908220536837 : Int) * 36264348921754399405000 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.lo) - (1 : Rat))) = N3.frac (24445396395230152730734908220536837) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (1496095561519 : Int) * (62301677051867203355438743552 : Int) = (66930572453341063702987578125 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082F03AtanValue.lo) = N3.frac (66930572453341063702987578125) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((24445396395230152730734908220536837 : Int) * 62301677051867203355438743552 + (66930572453341063702987578125 : Int) * 19936536656597505073740397936640000) * (19936536656597505073740397936640000 : Int) = (45863179580299293115690933220536837 : Int) * 19936536656597505073740397936640000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F03AtanValue.lo)) = N3.frac (45863179580299293115690933220536837) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1463658161123 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (364146533347 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.hi) - (1 : Rat)) = N3.frac (364146533347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (134261316018092887126869 : Int) * (364146533347 : Int) * (39873073313195010147480795873280000 : Int) = (48890792790594566777487909328200543 : Int) * 36264348921754399405000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.hi) - (1 : Rat))) = N3.frac (48890792790594566777487909328200543) (39873073313195010147480795873280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (1496095561521 : Int) * (62301677051867203355438743552 : Int) = (66930572453430537362524921875 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082F03AtanValue.hi) = N3.frac (66930572453430537362524921875) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((48890792790594566777487909328200543 : Int) * 62301677051867203355438743552 + (66930572453430537362524921875 : Int) * 39873073313195010147480795873280000) * (39873073313195010147480795873280000 : Int) = (91726359160790110689503859328200543 : Int) * 39873073313195010147480795873280000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F03AtanValue.hi)) = N3.frac (91726359160790110689503859328200543) (39873073313195010147480795873280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (19936536656597505073740397936640000 : Nat) := by decide +kernel
  have hInt79 : (2529381110867 : Int) * 19936536656597505073740397936640000 ≤ (45863179580299293115690933220536837 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (45863179580299293115690933220536837 : Int) * 1099511627776 < ((2529381110867 : Int)+1) * 19936536656597505073740397936640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F03AtanValue.lo))) = N3.frac (2529381110867) 1099511627776 := root129_rdn_cert (2529381110867 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (39873073313195010147480795873280000 : Nat) := by decide +kernel
  have hInt83 : ((2529381110873 : Int)-1) * 39873073313195010147480795873280000 < (91726359160790110689503859328200543 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (91726359160790110689503859328200543 : Int) * 1099511627776 ≤ (2529381110873 : Int) * 39873073313195010147480795873280000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F03AtanValue.hi))) = N3.frac (2529381110873) 1099511627776 := root129_rup_cert (2529381110873 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082F03.g.lo = N3.frac (2529381110867) (1099511627776) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2529381110867 : Int) * 1099511627776 = (2529381110867 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F03AtanValue.lo))) = q11EdgeS005G024082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082F03.g.hi = N3.frac (2529381110873) (1099511627776) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2529381110873 : Int) * 1099511627776 = (2529381110873 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F03AtanValue.hi))) = q11EdgeS005G024082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082F03.l.lo = N3.frac (731829080561) (549755813888) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (731829080561 : Int) * 549755813888 = (731829080561 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.lo) = q11EdgeS005G024082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082F03.l.hi = N3.frac (1463658161123) (1099511627776) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1463658161123 : Int) * 1099511627776 = (1463658161123 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F03LogValue.hi) = q11EdgeS005G024082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082F03.a.lo = N3.frac (1496095561519) (1099511627776) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1496095561519 : Int) * 1099511627776 = (1496095561519 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082F03AtanValue.lo = q11EdgeS005G024082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082F03.a.hi = N3.frac (1496095561521) (1099511627776) := by simp only [q11EdgeS005G024082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1496095561521 : Int) * 1099511627776 = (1496095561521 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082F03AtanValue.hi = q11EdgeS005G024082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082F03_exact : edge (q11EdgeS005G024082X + frequencyEdge 3) q11EdgeS005G024082Y = q11EdgeS005G024082F03 := by
  rw [q11EdgeS005G024082F03U_exact]
  exact q11EdgeS005G024082F03AtU_exact

end Li2Lean.P0.Q11Data
end
