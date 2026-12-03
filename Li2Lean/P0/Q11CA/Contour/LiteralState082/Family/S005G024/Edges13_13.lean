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

def q11EdgeS005G024082F04U : Rat := ((170525664939847286531869 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082F04LogArgument : Rat := ((29898769264079923301802161273349068597952633161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082F04AtanArgument : Rat := ((170525664939847286531869 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082F04U_exact : q11EdgeS005G024082X + frequencyEdge 4 = q11EdgeS005G024082F04U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 2 + (9 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (170525664939847286531869 : Int) * 36264348921754399405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X + frequencyEdge 4) = N3.frac (170525664939847286531869) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082F04U = N3.frac (170525664939847286531869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (170525664939847286531869 : Int) * 36264348921754399405000 = (170525664939847286531869 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X + frequencyEdge 4) = q11EdgeS005G024082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082F04LogArgument_exact : q11EdgeS005G024082F04U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082F04LogArgument := by
  have hBridge1 : q11EdgeS005G024082F04U = N3.frac (170525664939847286531869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (170525664939847286531869 : Int) * (170525664939847286531869 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (29079002403177062072203358773349068597952633161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F04U * q11EdgeS005G024082F04U) = N3.frac (29079002403177062072203358773349068597952633161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04U ^ 2) = (q11EdgeS005G024082F04U * q11EdgeS005G024082F04U) := pow_two q11EdgeS005G024082F04U
  have hBridge8 : (q11EdgeS005G024082F04U ^ 2) = N3.frac (29079002403177062072203358773349068597952633161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((29079002403177062072203358773349068597952633161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (29898769264079923301802161273349068597952633161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082F04U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (29898769264079923301802161273349068597952633161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082F04LogArgument = N3.frac (29898769264079923301802161273349068597952633161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (29898769264079923301802161273349068597952633161 : Int) * 1315103002718749470738998702472264354025000000 = (29898769264079923301802161273349068597952633161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082F04U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082F04AtanArgument_exact : q11EdgeS005G024082F04U / q11EdgeS005G024082Y = q11EdgeS005G024082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G024082F04U = N3.frac (170525664939847286531869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (170525664939847286531869 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (170525664939847286531869 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F04U / q11EdgeS005G024082Y) = N3.frac (170525664939847286531869) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082F04AtanArgument = N3.frac (170525664939847286531869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (170525664939847286531869 : Int) * 28631571051950000000000 = (170525664939847286531869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082F04U / q11EdgeS005G024082Y) = q11EdgeS005G024082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082F04LogK : Int := 5
def q11EdgeS005G024082F04LogDown : Rat := ((781166104339 : Rat) / 1099511627776)
def q11EdgeS005G024082F04LogUp : Rat := ((195291526085 : Rat) / 274877906944)
def q11EdgeS005G024082F04LogY : Rat := ((-318345523437 : Rat) / 1880677732115)
theorem q11EdgeS005G024082F04LogK_exact : logRed q11EdgeS005G024082F04LogArgument = q11EdgeS005G024082F04LogK := by
  have hBridge1 : q11EdgeS005G024082F04LogArgument = N3.frac (29898769264079923301802161273349068597952633161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-40691028923827517499847519807003370833783559 : Int) * 29898769264079923301802161273349068597952633161 + (925107525719571579503987770283611248596309456 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082F04LogArgument.num = (29898769264079923301802161273349068597952633161 : Int) ∧ q11EdgeS005G024082F04LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (-40691028923827517499847519807003370833783559) (925107525719571579503987770283611248596309456) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 154 ≤ 29898769264079923301802161273349068597952633161 := by decide +kernel
  have hInt6 : (29898769264079923301802161273349068597952633161 : Nat) < 2 ^ (154 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 29898769264079923301802161273349068597952633161 = 154 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hInt9 : (1315103002718749470738998702472264354025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1315103002718749470738998702472264354025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (42083296086999983063647958479112459328800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (29898769264079923301802161273349068597952633161 : Int) * 1 * (42083296086999983063647958479112459328800000000 : Int) = (29898769264079923301802161273349068597952633161 : Int) * 1315103002718749470738998702472264354025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F04LogArgument / pow2z (5 : Int)) = N3.frac (29898769264079923301802161273349068597952633161) (42083296086999983063647958479112459328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (42083296086999983063647958479112459328800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (29898769264079923301802161273349068597952633161 : Int) * 3 ≤ (4 : Int) * 42083296086999983063647958479112459328800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (42083296086999983063647958479112459328800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 42083296086999983063647958479112459328800000000 ≤ (29898769264079923301802161273349068597952633161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (154 : Int) - 149 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 29898769264079923301802161273349068597952633161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G024082F04LogDown_exact : rdn (q11EdgeS005G024082F04LogArgument / pow2z q11EdgeS005G024082F04LogK) = q11EdgeS005G024082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G024082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F04LogArgument = N3.frac (29898769264079923301802161273349068597952633161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (42083296086999983063647958479112459328800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29898769264079923301802161273349068597952633161 : Int) * 1 * (42083296086999983063647958479112459328800000000 : Int) = (29898769264079923301802161273349068597952633161 : Int) * 1315103002718749470738998702472264354025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F04LogArgument / pow2z q11EdgeS005G024082F04LogK) = N3.frac (29898769264079923301802161273349068597952633161) (42083296086999983063647958479112459328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (42083296086999983063647958479112459328800000000 : Nat) := by decide +kernel
  have hInt17 : (781166104339 : Int) * 42083296086999983063647958479112459328800000000 ≤ (29898769264079923301802161273349068597952633161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (29898769264079923301802161273349068597952633161 : Int) * 1099511627776 < ((781166104339 : Int)+1) * 42083296086999983063647958479112459328800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082F04LogArgument / pow2z q11EdgeS005G024082F04LogK)) = N3.frac (781166104339) 1099511627776 := root129_rdn_cert (781166104339 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082F04LogDown = N3.frac (781166104339) (1099511627776) := by simp only [q11EdgeS005G024082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (781166104339 : Int) * 1099511627776 = (781166104339 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082F04LogArgument / pow2z q11EdgeS005G024082F04LogK)) = q11EdgeS005G024082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082F04LogUp_exact : rup (q11EdgeS005G024082F04LogArgument / pow2z q11EdgeS005G024082F04LogK) = q11EdgeS005G024082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G024082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F04LogArgument = N3.frac (29898769264079923301802161273349068597952633161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (42083296086999983063647958479112459328800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (29898769264079923301802161273349068597952633161 : Int) * 1 * (42083296086999983063647958479112459328800000000 : Int) = (29898769264079923301802161273349068597952633161 : Int) * 1315103002718749470738998702472264354025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F04LogArgument / pow2z q11EdgeS005G024082F04LogK) = N3.frac (29898769264079923301802161273349068597952633161) (42083296086999983063647958479112459328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (42083296086999983063647958479112459328800000000 : Nat) := by decide +kernel
  have hInt17 : ((781166104340 : Int)-1) * 42083296086999983063647958479112459328800000000 < (29898769264079923301802161273349068597952633161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (29898769264079923301802161273349068597952633161 : Int) * 1099511627776 ≤ (781166104340 : Int) * 42083296086999983063647958479112459328800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082F04LogArgument / pow2z q11EdgeS005G024082F04LogK)) = N3.frac (781166104340) 1099511627776 := root129_rup_cert (781166104340 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082F04LogUp = N3.frac (195291526085) (274877906944) := by simp only [q11EdgeS005G024082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (781166104340 : Int) * 274877906944 = (195291526085 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082F04LogArgument / pow2z q11EdgeS005G024082F04LogK)) = q11EdgeS005G024082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082F04LogY_exact : logCoordinate q11EdgeS005G024082F04LogDown = q11EdgeS005G024082F04LogY := by
  have hBridge1 : q11EdgeS005G024082F04LogDown = N3.frac (781166104339) (1099511627776) := by simp only [q11EdgeS005G024082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((781166104339 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-318345523437 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082F04LogDown - (1 : Rat)) = N3.frac (-318345523437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((781166104339 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1880677732115 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082F04LogDown + (1 : Rat)) = N3.frac (1880677732115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-318345523437 : Int) * 1099511627776 * (1880677732115 : Int) = (-318345523437 : Int) * 1099511627776 * (1880677732115 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082F04LogDown - (1 : Rat)) / (q11EdgeS005G024082F04LogDown + (1 : Rat))) = N3.frac (-318345523437) (1880677732115) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082F04LogDown = ((q11EdgeS005G024082F04LogDown - (1 : Rat)) / (q11EdgeS005G024082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082F04LogDown = N3.frac (-318345523437) (1880677732115) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-318345523437 : Int) * 1880677732115 = (-318345523437 : Int) * 1880677732115 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082F04LogDown = q11EdgeS005G024082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082F04LogH0 : Rat := ((6148042593523775938624512616849158614561304432239924802831880530131543509682915934829799978015066203694996055776328345481124 : Rat) / 6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875)
def q11EdgeS005G024082F04LogH1 : Rat := ((1751718012563914678777472356871324137920402803450887991380674831178987442011139859557211641761820363 : Rat) / 5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625)
def q11EdgeS005G024082F04LogH2 : Rat := ((99381668982496113617664008061261907026109869696024333009494536478063197984 : Rat) / 486719761427285776372753144023777569526354271708490115847136021696843421875)
def q11EdgeS005G024082F04LogH3 : Rat := ((20106955171005669982696849154878997071950060382561 : Rat) / 137610069666457921400319674571987260157669165906875)
def q11EdgeS005G024082F04LogH4 : Rat := ((39818530903436814372742196 : Rat) / 350157924475248750534949275)
def q11EdgeS005G024082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082F04LogP1 : Rat := ((101343872292377516292969 : Rat) / 3536948732073219702373225)
def q11EdgeS005G024082F04LogP2 : Rat := ((10270580451213723259229741705581353055838834961 : Rat) / 12510006333314356490938152233817023650697196900625)
def q11EdgeS005G024082F04LogP3 : Rat := ((1040860393616392617839791037860147572410497283044340277647184515689209 : Rat) / 44247251038844161488432104002161597229668570155317283258830547426985765625)
def q11EdgeS005G024082F04LogP4 : Rat := ((105484822804853487257383658589782267943997811294854293505104835471840648570139955801795871521 : Rat) / 156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625)
def q11EdgeS005G024082F04LogP5 : Rat := ((10690240411119143289652918951581202736167252911848296212743112486838930921831762022979013194176867277661456519635849 : Rat) / 553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625)
def q11EdgeS005G024082F04LogP6 : Rat := ((1083390358999271774273987280737372843339146190308759166124478494593128568120646333168721675256839868703107744648682543289662010272279045681 : Rat) / 1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625)
theorem q11EdgeS005G024082F04LogH6_exact : hsum (q11EdgeS005G024082F04LogY ^ 2) 6 0 = q11EdgeS005G024082F04LogH6 := by
  have hBridge1 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge8 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082F04LogH5_exact : hsum (q11EdgeS005G024082F04LogY ^ 2) 5 1 = q11EdgeS005G024082F04LogH5 := by
  have hBridge1 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge8 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101343872292377516292969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3536948732073219702373225 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH6)) = q11EdgeS005G024082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 5 0 q11EdgeS005G024082F04LogH6 q11EdgeS005G024082F04LogH5 q11EdgeS005G024082F04LogH6_exact hBridge32
theorem q11EdgeS005G024082F04LogH4_exact : hsum (q11EdgeS005G024082F04LogY ^ 2) 4 2 = q11EdgeS005G024082F04LogH4 := by
  have hBridge1 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge8 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F04LogH4 = N3.frac (39818530903436814372742196) (350157924475248750534949275) := by simp only [q11EdgeS005G024082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (38906436052805416726105475 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101343872292377516292969 : Int) * (1 : Int) * (38906436052805416726105475 : Int) = (101343872292377516292969 : Int) * 3536948732073219702373225 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH5) = N3.frac (101343872292377516292969) (38906436052805416726105475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (38906436052805416726105475 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (350157924475248750534949275 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 38906436052805416726105475 + (101343872292377516292969 : Int) * 9) * (350157924475248750534949275 : Int) = (39818530903436814372742196 : Int) * 9 * 38906436052805416726105475 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH5)) = N3.frac (39818530903436814372742196) (350157924475248750534949275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (350157924475248750534949275 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (350157924475248750534949275 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (39818530903436814372742196 : Int) * 350157924475248750534949275 = (39818530903436814372742196 : Int) * 350157924475248750534949275 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH5)) = q11EdgeS005G024082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 4 1 q11EdgeS005G024082F04LogH5 q11EdgeS005G024082F04LogH4 q11EdgeS005G024082F04LogH5_exact hBridge32
theorem q11EdgeS005G024082F04LogH3_exact : hsum (q11EdgeS005G024082F04LogY ^ 2) 3 3 = q11EdgeS005G024082F04LogH3 := by
  have hBridge1 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge8 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F04LogH3 = N3.frac (20106955171005669982696849154878997071950060382561) (137610069666457921400319674571987260157669165906875) := by simp only [q11EdgeS005G024082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F04LogH4 = N3.frac (39818530903436814372742196) (350157924475248750534949275) := by simp only [q11EdgeS005G024082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (350157924475248750534949275 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (137610069666457921400319674571987260157669165906875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101343872292377516292969 : Int) * (39818530903436814372742196 : Int) * (137610069666457921400319674571987260157669165906875 : Int) = (448373790083109782651181358880817049425893824436 : Int) * 3536948732073219702373225 * 350157924475248750534949275 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH4) = N3.frac (448373790083109782651181358880817049425893824436) (137610069666457921400319674571987260157669165906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (137610069666457921400319674571987260157669165906875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (137610069666457921400319674571987260157669165906875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 137610069666457921400319674571987260157669165906875 + (448373790083109782651181358880817049425893824436 : Int) * 7) * (137610069666457921400319674571987260157669165906875 : Int) = (20106955171005669982696849154878997071950060382561 : Int) * 7 * 137610069666457921400319674571987260157669165906875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH4)) = N3.frac (20106955171005669982696849154878997071950060382561) (137610069666457921400319674571987260157669165906875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (137610069666457921400319674571987260157669165906875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137610069666457921400319674571987260157669165906875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20106955171005669982696849154878997071950060382561 : Int) * 137610069666457921400319674571987260157669165906875 = (20106955171005669982696849154878997071950060382561 : Int) * 137610069666457921400319674571987260157669165906875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH4)) = q11EdgeS005G024082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 3 2 q11EdgeS005G024082F04LogH4 q11EdgeS005G024082F04LogH3 q11EdgeS005G024082F04LogH4_exact hBridge32
theorem q11EdgeS005G024082F04LogH2_exact : hsum (q11EdgeS005G024082F04LogY ^ 2) 2 4 = q11EdgeS005G024082F04LogH2 := by
  have hBridge1 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge8 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F04LogH2 = N3.frac (99381668982496113617664008061261907026109869696024333009494536478063197984) (486719761427285776372753144023777569526354271708490115847136021696843421875) := by simp only [q11EdgeS005G024082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F04LogH3 = N3.frac (20106955171005669982696849154878997071950060382561) (137610069666457921400319674571987260157669165906875) := by simp only [q11EdgeS005G024082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (137610069666457921400319674571987260157669165906875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (486719761427285776372753144023777569526354271708490115847136021696843421875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101343872292377516292969 : Int) * (20106955171005669982696849154878997071950060382561 : Int) * (486719761427285776372753144023777569526354271708490115847136021696843421875 : Int) = (2037716697038958343113379256506393120839015354326309840067332138694513609 : Int) * 3536948732073219702373225 * 137610069666457921400319674571987260157669165906875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH3) = N3.frac (2037716697038958343113379256506393120839015354326309840067332138694513609) (486719761427285776372753144023777569526354271708490115847136021696843421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (486719761427285776372753144023777569526354271708490115847136021696843421875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (486719761427285776372753144023777569526354271708490115847136021696843421875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 486719761427285776372753144023777569526354271708490115847136021696843421875 + (2037716697038958343113379256506393120839015354326309840067332138694513609 : Int) * 5) * (486719761427285776372753144023777569526354271708490115847136021696843421875 : Int) = (99381668982496113617664008061261907026109869696024333009494536478063197984 : Int) * 5 * 486719761427285776372753144023777569526354271708490115847136021696843421875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH3)) = N3.frac (99381668982496113617664008061261907026109869696024333009494536478063197984) (486719761427285776372753144023777569526354271708490115847136021696843421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (486719761427285776372753144023777569526354271708490115847136021696843421875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (486719761427285776372753144023777569526354271708490115847136021696843421875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (99381668982496113617664008061261907026109869696024333009494536478063197984 : Int) * 486719761427285776372753144023777569526354271708490115847136021696843421875 = (99381668982496113617664008061261907026109869696024333009494536478063197984 : Int) * 486719761427285776372753144023777569526354271708490115847136021696843421875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH3)) = q11EdgeS005G024082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 2 3 q11EdgeS005G024082F04LogH3 q11EdgeS005G024082F04LogH2 q11EdgeS005G024082F04LogH3_exact hBridge32
theorem q11EdgeS005G024082F04LogH1_exact : hsum (q11EdgeS005G024082F04LogY ^ 2) 1 5 = q11EdgeS005G024082F04LogH1 := by
  have hBridge1 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge8 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F04LogH1 = N3.frac (1751718012563914678777472356871324137920402803450887991380674831178987442011139859557211641761820363) (5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625) := by simp only [q11EdgeS005G024082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F04LogH2 = N3.frac (99381668982496113617664008061261907026109869696024333009494536478063197984) (486719761427285776372753144023777569526354271708490115847136021696843421875) := by simp only [q11EdgeS005G024082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (486719761427285776372753144023777569526354271708490115847136021696843421875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1721502843055218413014117734277463812397985448635405913187457107982848829952478063888152167379296875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101343872292377516292969 : Int) * (99381668982496113617664008061261907026109869696024333009494536478063197984 : Int) * (1721502843055218413014117734277463812397985448635405913187457107982848829952478063888152167379296875 : Int) = (10071723169565421921118207531286775174139118271827359397739241065379537352887265223019824794174496 : Int) * 3536948732073219702373225 * 486719761427285776372753144023777569526354271708490115847136021696843421875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH2) = N3.frac (10071723169565421921118207531286775174139118271827359397739241065379537352887265223019824794174496) (1721502843055218413014117734277463812397985448635405913187457107982848829952478063888152167379296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1721502843055218413014117734277463812397985448635405913187457107982848829952478063888152167379296875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1721502843055218413014117734277463812397985448635405913187457107982848829952478063888152167379296875 + (10071723169565421921118207531286775174139118271827359397739241065379537352887265223019824794174496 : Int) * 3) * (5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625 : Int) = (1751718012563914678777472356871324137920402803450887991380674831178987442011139859557211641761820363 : Int) * 3 * 1721502843055218413014117734277463812397985448635405913187457107982848829952478063888152167379296875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH2)) = N3.frac (1751718012563914678777472356871324137920402803450887991380674831178987442011139859557211641761820363) (5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1751718012563914678777472356871324137920402803450887991380674831178987442011139859557211641761820363 : Int) * 5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625 = (1751718012563914678777472356871324137920402803450887991380674831178987442011139859557211641761820363 : Int) * 5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH2)) = q11EdgeS005G024082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 1 4 q11EdgeS005G024082F04LogH2 q11EdgeS005G024082F04LogH1 q11EdgeS005G024082F04LogH2_exact hBridge32
theorem q11EdgeS005G024082F04LogH0_exact : hsum (q11EdgeS005G024082F04LogY ^ 2) 0 6 = q11EdgeS005G024082F04LogH0 := by
  have hBridge1 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge8 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F04LogH0 = N3.frac (6148042593523775938624512616849158614561304432239924802831880530131543509682915934829799978015066203694996055776328345481124) (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875) := by simp only [q11EdgeS005G024082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F04LogH1 = N3.frac (1751718012563914678777472356871324137920402803450887991380674831178987442011139859557211641761820363) (5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625) := by simp only [q11EdgeS005G024082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (101343872292377516292969 : Int) * (1751718012563914678777472356871324137920402803450887991380674831178987442011139859557211641761820363 : Int) * (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 : Int) = (59175295519178240928012838152679532630458743299203896546543187067646411301140334935717307221369270191361724949159019309249 : Int) * 3536948732073219702373225 * 5164508529165655239042353202832391437193956345906217739562371323948546489857434191664456502137890625 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH1) = N3.frac (59175295519178240928012838152679532630458743299203896546543187067646411301140334935717307221369270191361724949159019309249) (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 + (59175295519178240928012838152679532630458743299203896546543187067646411301140334935717307221369270191361724949159019309249 : Int) * 1) * (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 : Int) = (6148042593523775938624512616849158614561304432239924802831880530131543509682915934829799978015066203694996055776328345481124 : Int) * 1 * 6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH1)) = N3.frac (6148042593523775938624512616849158614561304432239924802831880530131543509682915934829799978015066203694996055776328345481124) (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6148042593523775938624512616849158614561304432239924802831880530131543509682915934829799978015066203694996055776328345481124 : Int) * 6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 = (6148042593523775938624512616849158614561304432239924802831880530131543509682915934829799978015066203694996055776328345481124 : Int) * 6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082F04LogY ^ 2) * q11EdgeS005G024082F04LogH1)) = q11EdgeS005G024082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 0 5 q11EdgeS005G024082F04LogH1 q11EdgeS005G024082F04LogH0 q11EdgeS005G024082F04LogH1_exact hBridge32
theorem q11EdgeS005G024082F04LogP0_exact : (q11EdgeS005G024082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082F04LogP0 := by
  have hBridge1 : q11EdgeS005G024082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082F04LogP1_exact : (q11EdgeS005G024082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082F04LogP1 := by
  have hBridge1 : q11EdgeS005G024082F04LogP1 = N3.frac (101343872292377516292969) (3536948732073219702373225) := by simp only [q11EdgeS005G024082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge10 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (101343872292377516292969 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1 * 3536948732073219702373225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F04LogP0 * (q11EdgeS005G024082F04LogY ^ 2)) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (101343872292377516292969 : Int) * 3536948732073219702373225 = (101343872292377516292969 : Int) * 3536948732073219702373225 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F04LogP0 * (q11EdgeS005G024082F04LogY ^ 2)) = q11EdgeS005G024082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 0 q11EdgeS005G024082F04LogP0 q11EdgeS005G024082F04LogP1 q11EdgeS005G024082F04LogP0_exact hBridge19
theorem q11EdgeS005G024082F04LogP2_exact : (q11EdgeS005G024082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082F04LogP2 := by
  have hBridge1 : q11EdgeS005G024082F04LogP2 = N3.frac (10270580451213723259229741705581353055838834961) (12510006333314356490938152233817023650697196900625) := by simp only [q11EdgeS005G024082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F04LogP1 = N3.frac (101343872292377516292969) (3536948732073219702373225) := by simp only [q11EdgeS005G024082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge10 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge9.trans hBridge8
  have hInt11 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12510006333314356490938152233817023650697196900625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (101343872292377516292969 : Int) * (101343872292377516292969 : Int) * (12510006333314356490938152233817023650697196900625 : Int) = (10270580451213723259229741705581353055838834961 : Int) * 3536948732073219702373225 * 3536948732073219702373225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F04LogP1 * (q11EdgeS005G024082F04LogY ^ 2)) = N3.frac (10270580451213723259229741705581353055838834961) (12510006333314356490938152233817023650697196900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12510006333314356490938152233817023650697196900625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (12510006333314356490938152233817023650697196900625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10270580451213723259229741705581353055838834961 : Int) * 12510006333314356490938152233817023650697196900625 = (10270580451213723259229741705581353055838834961 : Int) * 12510006333314356490938152233817023650697196900625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F04LogP1 * (q11EdgeS005G024082F04LogY ^ 2)) = q11EdgeS005G024082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 1 q11EdgeS005G024082F04LogP1 q11EdgeS005G024082F04LogP2 q11EdgeS005G024082F04LogP1_exact hBridge19
theorem q11EdgeS005G024082F04LogP3_exact : (q11EdgeS005G024082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082F04LogP3 := by
  have hBridge1 : q11EdgeS005G024082F04LogP3 = N3.frac (1040860393616392617839791037860147572410497283044340277647184515689209) (44247251038844161488432104002161597229668570155317283258830547426985765625) := by simp only [q11EdgeS005G024082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F04LogP2 = N3.frac (10270580451213723259229741705581353055838834961) (12510006333314356490938152233817023650697196900625) := by simp only [q11EdgeS005G024082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge10 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge9.trans hBridge8
  have hInt11 : (12510006333314356490938152233817023650697196900625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (44247251038844161488432104002161597229668570155317283258830547426985765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10270580451213723259229741705581353055838834961 : Int) * (101343872292377516292969 : Int) * (44247251038844161488432104002161597229668570155317283258830547426985765625 : Int) = (1040860393616392617839791037860147572410497283044340277647184515689209 : Int) * 12510006333314356490938152233817023650697196900625 * 3536948732073219702373225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F04LogP2 * (q11EdgeS005G024082F04LogY ^ 2)) = N3.frac (1040860393616392617839791037860147572410497283044340277647184515689209) (44247251038844161488432104002161597229668570155317283258830547426985765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44247251038844161488432104002161597229668570155317283258830547426985765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (44247251038844161488432104002161597229668570155317283258830547426985765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1040860393616392617839791037860147572410497283044340277647184515689209 : Int) * 44247251038844161488432104002161597229668570155317283258830547426985765625 = (1040860393616392617839791037860147572410497283044340277647184515689209 : Int) * 44247251038844161488432104002161597229668570155317283258830547426985765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F04LogP2 * (q11EdgeS005G024082F04LogY ^ 2)) = q11EdgeS005G024082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 2 q11EdgeS005G024082F04LogP2 q11EdgeS005G024082F04LogP3 q11EdgeS005G024082F04LogP2_exact hBridge19
theorem q11EdgeS005G024082F04LogP4_exact : (q11EdgeS005G024082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082F04LogP4 := by
  have hBridge1 : q11EdgeS005G024082F04LogP4 = N3.frac (105484822804853487257383658589782267943997811294854293505104835471840648570139955801795871521) (156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625) := by simp only [q11EdgeS005G024082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F04LogP3 = N3.frac (1040860393616392617839791037860147572410497283044340277647184515689209) (44247251038844161488432104002161597229668570155317283258830547426985765625) := by simp only [q11EdgeS005G024082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge10 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge9.trans hBridge8
  have hInt11 : (44247251038844161488432104002161597229668570155317283258830547426985765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1040860393616392617839791037860147572410497283044340277647184515689209 : Int) * (101343872292377516292969 : Int) * (156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625 : Int) = (105484822804853487257383658589782267943997811294854293505104835471840648570139955801795871521 : Int) * 44247251038844161488432104002161597229668570155317283258830547426985765625 * 3536948732073219702373225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F04LogP3 * (q11EdgeS005G024082F04LogY ^ 2)) = N3.frac (105484822804853487257383658589782267943997811294854293505104835471840648570139955801795871521) (156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (105484822804853487257383658589782267943997811294854293505104835471840648570139955801795871521 : Int) * 156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625 = (105484822804853487257383658589782267943997811294854293505104835471840648570139955801795871521 : Int) * 156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F04LogP3 * (q11EdgeS005G024082F04LogY ^ 2)) = q11EdgeS005G024082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 3 q11EdgeS005G024082F04LogP3 q11EdgeS005G024082F04LogP4 q11EdgeS005G024082F04LogP3_exact hBridge19
theorem q11EdgeS005G024082F04LogP5_exact : (q11EdgeS005G024082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082F04LogP5 := by
  have hBridge1 : q11EdgeS005G024082F04LogP5 = N3.frac (10690240411119143289652918951581202736167252911848296212743112486838930921831762022979013194176867277661456519635849) (553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625) := by simp only [q11EdgeS005G024082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F04LogP4 = N3.frac (105484822804853487257383658589782267943997811294854293505104835471840648570139955801795871521) (156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625) := by simp only [q11EdgeS005G024082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge10 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge9.trans hBridge8
  have hInt11 : (156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105484822804853487257383658589782267943997811294854293505104835471840648570139955801795871521 : Int) * (101343872292377516292969 : Int) * (553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625 : Int) = (10690240411119143289652918951581202736167252911848296212743112486838930921831762022979013194176867277661456519635849 : Int) * 156500258459565310274010703116133073854362313512309628471587009816622620904770733080741106125390625 * 3536948732073219702373225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F04LogP4 * (q11EdgeS005G024082F04LogY ^ 2)) = N3.frac (10690240411119143289652918951581202736167252911848296212743112486838930921831762022979013194176867277661456519635849) (553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10690240411119143289652918951581202736167252911848296212743112486838930921831762022979013194176867277661456519635849 : Int) * 553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625 = (10690240411119143289652918951581202736167252911848296212743112486838930921831762022979013194176867277661456519635849 : Int) * 553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F04LogP4 * (q11EdgeS005G024082F04LogY ^ 2)) = q11EdgeS005G024082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 4 q11EdgeS005G024082F04LogP4 q11EdgeS005G024082F04LogP5 q11EdgeS005G024082F04LogP4_exact hBridge19
theorem q11EdgeS005G024082F04LogP6_exact : (q11EdgeS005G024082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082F04LogP6 := by
  have hBridge1 : q11EdgeS005G024082F04LogP6 = N3.frac (1083390358999271774273987280737372843339146190308759166124478494593128568120646333168721675256839868703107744648682543289662010272279045681) (1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625) := by simp only [q11EdgeS005G024082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F04LogP5 = N3.frac (10690240411119143289652918951581202736167252911848296212743112486838930921831762022979013194176867277661456519635849) (553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625) := by simp only [q11EdgeS005G024082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge10 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge9.trans hBridge8
  have hInt11 : (553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10690240411119143289652918951581202736167252911848296212743112486838930921831762022979013194176867277661456519635849 : Int) * (101343872292377516292969 : Int) * (1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625 : Int) = (1083390358999271774273987280737372843339146190308759166124478494593128568120646333168721675256839868703107744648682543289662010272279045681 : Int) * 553533390727690699790590888972407189266440517176429173298667031187627008943797781808552970072154266682148575529742666015625 * 3536948732073219702373225 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F04LogP5 * (q11EdgeS005G024082F04LogY ^ 2)) = N3.frac (1083390358999271774273987280737372843339146190308759166124478494593128568120646333168721675256839868703107744648682543289662010272279045681) (1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1083390358999271774273987280737372843339146190308759166124478494593128568120646333168721675256839868703107744648682543289662010272279045681 : Int) * 1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625 = (1083390358999271774273987280737372843339146190308759166124478494593128568120646333168721675256839868703107744648682543289662010272279045681 : Int) * 1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F04LogP5 * (q11EdgeS005G024082F04LogY ^ 2)) = q11EdgeS005G024082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04LogY ^ 2) 5 q11EdgeS005G024082F04LogP5 q11EdgeS005G024082F04LogP6 q11EdgeS005G024082F04LogP5_exact hBridge19
def q11EdgeS005G024082F04LogPositive : QI := ⟨((1717383465741 : Rat) / 549755813888), ((3434766931909 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082F04LogPositive_exact : logPos q11EdgeS005G024082F04LogArgument q11EdgeS005G024082F04LogK = q11EdgeS005G024082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082F04LogArgument q11EdgeS005G024082F04LogK q11EdgeS005G024082F04LogDown q11EdgeS005G024082F04LogUp q11EdgeS005G024082F04LogY q11EdgeS005G024082F04LogH0 q11EdgeS005G024082F04LogP6 q11EdgeS005G024082F04LogPositive
    q11EdgeS005G024082F04LogDown_exact q11EdgeS005G024082F04LogUp_exact q11EdgeS005G024082F04LogY_exact q11EdgeS005G024082F04LogH0_exact q11EdgeS005G024082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F04LogDown = N3.frac (781166104339) (1099511627776) := by simp only [q11EdgeS005G024082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082F04LogUp = N3.frac (195291526085) (274877906944) := by simp only [q11EdgeS005G024082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082F04LogY = N3.frac (-318345523437) (1880677732115) := by simp only [q11EdgeS005G024082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082F04LogH0 = N3.frac (6148042593523775938624512616849158614561304432239924802831880530131543509682915934829799978015066203694996055776328345481124) (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875) := by simp only [q11EdgeS005G024082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082F04LogP6 = N3.frac (1083390358999271774273987280737372843339146190308759166124478494593128568120646333168721675256839868703107744648682543289662010272279045681) (1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625) := by simp only [q11EdgeS005G024082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (781166104339 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1880677732115 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-318345523437 : Int) * 1 < (0 : Int) * 1880677732115 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G024082F04LogY) = N3.frac (318345523437) (1880677732115) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-318345523437) (1880677732115))
  have hInt18 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-318345523437 : Int) * (6148042593523775938624512616849158614561304432239924802831880530131543509682915934829799978015066203694996055776328345481124 : Int) * (11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625 : Int) = (-1957201837548297477486126454809856024825556189606926959727034027275775269054747951169860853507217342887491982873765694536168593383103188 : Int) * 1880677732115 * 6088867298004597697696499778696479081930845688940720906285337343063897098381775599894082670793696933503634330827169326171875 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0) = N3.frac (-1957201837548297477486126454809856024825556189606926959727034027275775269054747951169860853507217342887491982873765694536168593383103188) (11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1957201837548297477486126454809856024825556189606926959727034027275775269054747951169860853507217342887491982873765694536168593383103188 : Int) * (11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625 : Int) = (-3914403675096594954972252909619712049651112379213853919454068054551550538109495902339721707014434685774983965747531389072337186766206376 : Int) * 1 * 11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0)) = N3.frac (-3914403675096594954972252909619712049651112379213853919454068054551550538109495902339721707014434685774983965747531389072337186766206376) (11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3682027019013456283101883562630232426113386154035200485571432803547946741772502349393332345386367377298240701963441063586064338683734549378302023137918701171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (318345523437 : Int) * (1083390358999271774273987280737372843339146190308759166124478494593128568120646333168721675256839868703107744648682543289662010272279045681 : Int) * (3682027019013456283101883562630232426113386154035200485571432803547946741772502349393332345386367377298240701963441063586064338683734549378302023137918701171875 : Int) = (344892470922222516483072191539419225141029492866506353385868745059899288361805468299351396545806219416781189318793379915991864570942343688244779125597 : Int) * 1880677732115 * 1957819224494495728035246686222889279787438822538068431268879900765489338597895982029192392996872178685210487415204774452721488181937796367431640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) = N3.frac (344892470922222516483072191539419225141029492866506353385868745059899288361805468299351396545806219416781189318793379915991864570942343688244779125597) (3682027019013456283101883562630232426113386154035200485571432803547946741772502349393332345386367377298240701963441063586064338683734549378302023137918701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1880677732115 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-318345523437 : Int) * (-318345523437 : Int) * (3536948732073219702373225 : Int) = (101343872292377516292969 : Int) * 1880677732115 * 1880677732115 := by decide +kernel
  have hBridge37 : (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) = N3.frac (101343872292377516292969) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G024082F04LogY ^ 2) = (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogY) := pow_two q11EdgeS005G024082F04LogY
  have hBridge39 : (q11EdgeS005G024082F04LogY ^ 2) = N3.frac (101343872292377516292969) (3536948732073219702373225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3536948732073219702373225 - (101343872292377516292969 : Int) * 1) * (3536948732073219702373225 : Int) = (3435604859780842186080256 : Int) * 1 * 3536948732073219702373225 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2)) = N3.frac (3435604859780842186080256) (3536948732073219702373225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3682027019013456283101883562630232426113386154035200485571432803547946741772502349393332345386367377298240701963441063586064338683734549378302023137918701171875 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3536948732073219702373225 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (3576526231679946678155104406474093093893743357511046276586962381804311421919486449973896702386061724271222408225836659759935964030693701132101248614400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3435604859780842186080256 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (344892470922222516483072191539419225141029492866506353385868745059899288361805468299351396545806219416781189318793379915991864570942343688244779125597 : Int) * 3536948732073219702373225 * (3576526231679946678155104406474093093893743357511046276586962381804311421919486449973896702386061724271222408225836659759935964030693701132101248614400000000000 : Int) = (344892470922222516483072191539419225141029492866506353385868745059899288361805468299351396545806219416781189318793379915991864570942343688244779125597 : Int) * 3682027019013456283101883562630232426113386154035200485571432803547946741772502349393332345386367377298240701963441063586064338683734549378302023137918701171875 * (3435604859780842186080256 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2))) = N3.frac (344892470922222516483072191539419225141029492866506353385868745059899288361805468299351396545806219416781189318793379915991864570942343688244779125597) (3576526231679946678155104406474093093893743357511046276586962381804311421919486449973896702386061724271222408225836659759935964030693701132101248614400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3576526231679946678155104406474093093893743357511046276586962381804311421919486449973896702386061724271222408225836659759935964030693701132101248614400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (1788263115839973339077552203237046546946871678755523138293481190902155710959743224986948351193030862135611204112918329879967982015346850566050624307200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (344892470922222516483072191539419225141029492866506353385868745059899288361805468299351396545806219416781189318793379915991864570942343688244779125597 : Int) * (1788263115839973339077552203237046546946871678755523138293481190902155710959743224986948351193030862135611204112918329879967982015346850566050624307200000000000 : Int) = (344892470922222516483072191539419225141029492866506353385868745059899288361805468299351396545806219416781189318793379915991864570942343688244779125597 : Int) * 1 * 3576526231679946678155104406474093093893743357511046276586962381804311421919486449973896702386061724271222408225836659759935964030693701132101248614400000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2)))) = N3.frac (344892470922222516483072191539419225141029492866506353385868745059899288361805468299351396545806219416781189318793379915991864570942343688244779125597) (1788263115839973339077552203237046546946871678755523138293481190902155710959743224986948351193030862135611204112918329879967982015346850566050624307200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS005G024082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G024082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G024082F04LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G024082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((195291526085 : Int) * 1099511627776 - (781166104339 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G024082F04LogUp - q11EdgeS005G024082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (781166104339 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (781166104339 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (781166104339 : Int) = (1 : Int) * 1099511627776 * (781166104339 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082F04LogUp - q11EdgeS005G024082F04LogDown) / q11EdgeS005G024082F04LogDown) = N3.frac (1) (781166104339) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1788263115839973339077552203237046546946871678755523138293481190902155710959743224986948351193030862135611204112918329879967982015346850566050624307200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (3934178854847941345970614847121502403283117693262150904245658619984742564111435094971286372624667896698344649048420325735929560433763071245311373475840000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-3914403675096594954972252909619712049651112379213853919454068054551550538109495902339721707014434685774983965747531389072337186766206376 : Int) * 1788263115839973339077552203237046546946871678755523138293481190902155710959743224986948351193030862135611204112918329879967982015346850566050624307200000000000 - (344892470922222516483072191539419225141029492866506353385868745059899288361805468299351396545806219416781189318793379915991864570942343688244779125597 : Int) * 11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625) * (3934178854847941345970614847121502403283117693262150904245658619984742564111435094971286372624667896698344649048420325735929560433763071245311373475840000000000 : Int) = (-1344834429689348480480946701623961662982800341293937070662953694108046597249933879773164199563980342906938933945140662663620414659408430314811689596547173567539 : Int) * 11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625 * 1788263115839973339077552203237046546946871678755523138293481190902155710959743224986948351193030862135611204112918329879967982015346850566050624307200000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2))))) = N3.frac (-1344834429689348480480946701623961662982800341293937070662953694108046597249933879773164199563980342906938933945140662663620414659408430314811689596547173567539) (3934178854847941345970614847121502403283117693262150904245658619984742564111435094971286372624667896698344649048420325735929560433763071245311373475840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G024082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3934178854847941345970614847121502403283117693262150904245658619984742564111435094971286372624667896698344649048420325735929560433763071245311373475840000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1344834429689348480480946701623961662982800341293937070662953694108046597249933879773164199563980342906938933945140662663620414659408430314811689596547173567539 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 3934178854847941345970614847121502403283117693262150904245658619984742564111435094971286372624667896698344649048420325735929560433763071245311373475840000000000) * (38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000 : Int) = (120019438238209725236738083558524978142750952999719332972941403566225014005670584021397166707325752495187321347197035494577192894077039526858622680152341403766146268261 : Int) * 3934178854847941345970614847121502403283117693262150904245658619984742564111435094971286372624667896698344649048420325735929560433763071245311373475840000000000 * 200000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2))))) + ((q11EdgeS005G024082F04LogK : Rat) * L2.lo)) = N3.frac (120019438238209725236738083558524978142750952999719332972941403566225014005670584021397166707325752495187321347197035494577192894077039526858622680152341403766146268261) (38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1788263115839973339077552203237046546946871678755523138293481190902155710959743224986948351193030862135611204112918329879967982015346850566050624307200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-3914403675096594954972252909619712049651112379213853919454068054551550538109495902339721707014434685774983965747531389072337186766206376 : Int) * 1788263115839973339077552203237046546946871678755523138293481190902155710959743224986948351193030862135611204112918329879967982015346850566050624307200000000000 + (344892470922222516483072191539419225141029492866506353385868745059899288361805468299351396545806219416781189318793379915991864570942343688244779125597 : Int) * 11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625) * (19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000 : Int) = (-6724172140859108042115838145492220101046778753367036510251628696051120594931885054906100695234170990526957842556517148304647715145221131013326886841350727074561 : Int) * 11451197141160474662946803563372493670741240145541059730705875683431129720518366771655647031516612095938244974410296440370014589697265625 * 1788263115839973339077552203237046546946871678755523138293481190902155710959743224986948351193030862135611204112918329879967982015346850566050624307200000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2))))) = N3.frac (-6724172140859108042115838145492220101046778753367036510251628696051120594931885054906100695234170990526957842556517148304647715145221131013326886841350727074561) (19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (781166104339 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-6724172140859108042115838145492220101046778753367036510251628696051120594931885054906100695234170990526957842556517148304647715145221131013326886841350727074561 : Int) * 781166104339 + (1 : Int) * 19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000) * (19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000 : Int) = (-6724172140833926593298515683199641211169059137990754593577795156585615671767531339082505172442954809394627177477337486685074682135529264490809068268550727074561 : Int) * 19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000 * 781166104339 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2))))) + ((q11EdgeS005G024082F04LogUp - q11EdgeS005G024082F04LogDown) / q11EdgeS005G024082F04LogDown)) = N3.frac (-6724172140833926593298515683199641211169059137990754593577795156585615671767531339082505172442954809394627177477337486685074682135529264490809068268550727074561) (19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G024082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-6724172140833926593298515683199641211169059137990754593577795156585615671767531339082505172442954809394627177477337486685074682135529264490809068268550727074561 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000) * (38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000 : Int) = (120019438253078506114090763824719051653286515381861849222587988051158941910139879969215397936778355586035660510407938861863298377256186783160668810474664094282292331419 : Int) * 19670894274239706729853074235607512016415588466310754521228293099923712820557175474856431863123339483491723245242101628679647802168815356226556867379200000000000 * 100000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2))))) + ((q11EdgeS005G024082F04LogUp - q11EdgeS005G024082F04LogDown) / q11EdgeS005G024082F04LogDown)) + ((q11EdgeS005G024082F04LogK : Rat) * L2.hi)) = N3.frac (120019438253078506114090763824719051653286515381861849222587988051158941910139879969215397936778355586035660510407938861863298377256186783160668810474664094282292331419) (38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (3434766931482 : Int) * 38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000 ≤ (120019438238209725236738083558524978142750952999719332972941403566225014005670584021397166707325752495187321347197035494577192894077039526858622680152341403766146268261 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (120019438238209725236738083558524978142750952999719332972941403566225014005670584021397166707325752495187321347197035494577192894077039526858622680152341403766146268261 : Int) * 1099511627776 < ((3434766931482 : Int)+1) * 38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2))))) + ((q11EdgeS005G024082F04LogK : Rat) * L2.lo))) = N3.frac (3434766931482) 1099511627776 := root129_rdn_cert (3434766931482 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((3434766931909 : Int)-1) * 38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000 < (120019438253078506114090763824719051653286515381861849222587988051158941910139879969215397936778355586035660510407938861863298377256186783160668810474664094282292331419 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (120019438253078506114090763824719051653286515381861849222587988051158941910139879969215397936778355586035660510407938861863298377256186783160668810474664094282292331419 : Int) * 1099511627776 ≤ (3434766931909 : Int) * 38419715379374427206744285616420921907061696223263192424274009960788501602650733349328968482662772428694771963363479743514937113610967492629993881600000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2))))) + ((q11EdgeS005G024082F04LogUp - q11EdgeS005G024082F04LogDown) / q11EdgeS005G024082F04LogDown)) + ((q11EdgeS005G024082F04LogK : Rat) * L2.hi))) = N3.frac (3434766931909) 1099511627776 := root129_rup_cert (3434766931909 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G024082F04LogPositive.lo = N3.frac (1717383465741) (549755813888) := by simp only [q11EdgeS005G024082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G024082F04LogPositive.hi = N3.frac (3434766931909) (1099511627776) := by simp only [q11EdgeS005G024082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (3434766931482 : Int) * 549755813888 = (1717383465741 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2))))) + ((q11EdgeS005G024082F04LogK : Rat) * L2.lo))) = q11EdgeS005G024082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (3434766931909 : Int) * 1099511627776 = (3434766931909 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G024082F04LogY * q11EdgeS005G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F04LogY) * q11EdgeS005G024082F04LogP6) / ((1 : Rat) - (q11EdgeS005G024082F04LogY ^ 2))))) + ((q11EdgeS005G024082F04LogUp - q11EdgeS005G024082F04LogDown) / q11EdgeS005G024082F04LogDown)) + ((q11EdgeS005G024082F04LogK : Rat) * L2.hi))) = q11EdgeS005G024082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G024082F04LogValue : QI := ⟨((1717383465741 : Rat) / 549755813888), ((3434766931909 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082F04LogValue_exact : logI q11EdgeS005G024082F04LogArgument = q11EdgeS005G024082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082F04LogArgument q11EdgeS005G024082F04LogK q11EdgeS005G024082F04LogPositive q11EdgeS005G024082F04LogValue q11EdgeS005G024082F04LogK_exact q11EdgeS005G024082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F04LogArgument = N3.frac (29898769264079923301802161273349068597952633161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (29898769264079923301802161273349068597952633161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F04LogPositive.lo = N3.frac (1717383465741) (549755813888) := by simp only [q11EdgeS005G024082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082F04LogPositive.hi = N3.frac (3434766931909) (1099511627776) := by simp only [q11EdgeS005G024082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082F04LogValue.lo = N3.frac (1717383465741) (549755813888) := by simp only [q11EdgeS005G024082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082F04LogValue.hi = N3.frac (3434766931909) (1099511627776) := by simp only [q11EdgeS005G024082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1717383465741 : Int) * 549755813888 = (1717383465741 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082F04LogPositive.lo = q11EdgeS005G024082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3434766931909 : Int) * 1099511627776 = (3434766931909 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082F04LogPositive.hi = q11EdgeS005G024082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082F04AtanMagnitude : Rat := ((170525664939847286531869 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082F04AtanReduced : Rat := ((28631571051950000000000 : Rat) / 170525664939847286531869)
def q11EdgeS005G024082F04AtanRatio : Rat := ((-55999380732047286531869 : Rat) / 710734230811339146127476)
def q11EdgeS005G024082F04AtanDown : Rat := ((-43315748415 : Rat) / 549755813888)
def q11EdgeS005G024082F04AtanUp : Rat := ((-86631496829 : Rat) / 1099511627776)
def q11EdgeS005G024082F04AtanIndex : Nat := 1
theorem q11EdgeS005G024082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082F04AtanArgument = q11EdgeS005G024082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082F04AtanArgument = N3.frac (170525664939847286531869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 28631571051950000000000 ≤ (170525664939847286531869 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G024082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082F04AtanMagnitude = N3.frac (170525664939847286531869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (170525664939847286531869 : Int) * 28631571051950000000000 = (170525664939847286531869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082F04AtanArgument = q11EdgeS005G024082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082F04AtanMagnitude = q11EdgeS005G024082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G024082F04AtanMagnitude = N3.frac (170525664939847286531869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 28631571051950000000000 < (170525664939847286531869 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (170525664939847286531869 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (170525664939847286531869 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 28631571051950000000000 * (170525664939847286531869 : Int) = (28631571051950000000000 : Int) * 1 * (170525664939847286531869 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G024082F04AtanMagnitude) = N3.frac (28631571051950000000000) (170525664939847286531869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G024082F04AtanReduced = N3.frac (28631571051950000000000) (170525664939847286531869) := by simp only [q11EdgeS005G024082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (170525664939847286531869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (170525664939847286531869 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (28631571051950000000000 : Int) * 170525664939847286531869 = (28631571051950000000000 : Int) * 170525664939847286531869 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G024082F04AtanMagnitude) = q11EdgeS005G024082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G024082F04AtanIndex_exact : atIdx q11EdgeS005G024082F04AtanReduced = q11EdgeS005G024082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G024082F04AtanReduced = N3.frac (28631571051950000000000) (170525664939847286531869) := by simp only [q11EdgeS005G024082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (170525664939847286531869 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 170525664939847286531869 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (170525664939847286531869 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (28631571051950000000000 : Int) * 8 < (3 : Int) * 170525664939847286531869 := by decide +kernel
  have hBridge25 : q11EdgeS005G024082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G024082F04AtanIndex]
theorem q11EdgeS005G024082F04AtanRatio_exact : (q11EdgeS005G024082F04AtanReduced - (q11EdgeS005G024082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082F04AtanReduced * ((q11EdgeS005G024082F04AtanIndex : Rat) / 4)) = q11EdgeS005G024082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G024082F04AtanReduced = N3.frac (28631571051950000000000) (170525664939847286531869) := by simp only [q11EdgeS005G024082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G024082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G024082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G024082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (170525664939847286531869 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (682102659759389146127476 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((28631571051950000000000 : Int) * 4 - (1 : Int) * 170525664939847286531869) * (682102659759389146127476 : Int) = (-55999380732047286531869 : Int) * 170525664939847286531869 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082F04AtanReduced - ((q11EdgeS005G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-55999380732047286531869) (682102659759389146127476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (170525664939847286531869 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (170525664939847286531869 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28631571051950000000000 : Int) * (1 : Int) * (170525664939847286531869 : Int) = (7157892762987500000000 : Int) * 170525664939847286531869 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F04AtanReduced * ((q11EdgeS005G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (7157892762987500000000) (170525664939847286531869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (170525664939847286531869 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (170525664939847286531869 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 170525664939847286531869 + (7157892762987500000000 : Int) * 1) * (170525664939847286531869 : Int) = (177683557702834786531869 : Int) * 1 * 170525664939847286531869 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082F04AtanReduced * ((q11EdgeS005G024082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (177683557702834786531869) (170525664939847286531869) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (682102659759389146127476 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (170525664939847286531869 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (710734230811339146127476 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (177683557702834786531869 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-55999380732047286531869 : Int) * 170525664939847286531869 * (710734230811339146127476 : Int) = (-55999380732047286531869 : Int) * 682102659759389146127476 * (177683557702834786531869 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082F04AtanReduced - ((q11EdgeS005G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082F04AtanReduced * ((q11EdgeS005G024082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-55999380732047286531869) (710734230811339146127476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082F04AtanRatio = N3.frac (-55999380732047286531869) (710734230811339146127476) := by simp only [q11EdgeS005G024082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (710734230811339146127476 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (710734230811339146127476 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-55999380732047286531869 : Int) * 710734230811339146127476 = (-55999380732047286531869 : Int) * 710734230811339146127476 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082F04AtanReduced - ((q11EdgeS005G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082F04AtanReduced * ((q11EdgeS005G024082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082F04AtanDown_exact : rdn q11EdgeS005G024082F04AtanRatio = q11EdgeS005G024082F04AtanDown := by
  have hBridge1 : q11EdgeS005G024082F04AtanRatio = N3.frac (-55999380732047286531869) (710734230811339146127476) := by simp only [q11EdgeS005G024082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (710734230811339146127476 : Nat) := by decide +kernel
  have hInt3 : (-86631496830 : Int) * 710734230811339146127476 ≤ (-55999380732047286531869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-55999380732047286531869 : Int) * 1099511627776 < ((-86631496830 : Int)+1) * 710734230811339146127476 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082F04AtanRatio) = N3.frac (-86631496830) 1099511627776 := root129_rdn_cert (-86631496830 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-86631496830 : Int) * 549755813888 = (-43315748415 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082F04AtanRatio) = q11EdgeS005G024082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082F04AtanUp_exact : rup q11EdgeS005G024082F04AtanRatio = q11EdgeS005G024082F04AtanUp := by
  have hBridge1 : q11EdgeS005G024082F04AtanRatio = N3.frac (-55999380732047286531869) (710734230811339146127476) := by simp only [q11EdgeS005G024082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (710734230811339146127476 : Nat) := by decide +kernel
  have hInt3 : ((-86631496829 : Int)-1) * 710734230811339146127476 < (-55999380732047286531869 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-55999380732047286531869 : Int) * 1099511627776 ≤ (-86631496829 : Int) * 710734230811339146127476 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082F04AtanRatio) = N3.frac (-86631496829) 1099511627776 := root129_rup_cert (-86631496829 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082F04AtanUp = N3.frac (-86631496829) (1099511627776) := by simp only [q11EdgeS005G024082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-86631496829 : Int) * 1099511627776 = (-86631496829 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082F04AtanRatio) = q11EdgeS005G024082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082F04AtanH0 : Rat := ((193772767495586206220830562339448794698287066887967033400327568136384617591562934252888701518210205182403836192303748473 : Rat) / (77 * 2 ^ 390))
def q11EdgeS005G024082F04AtanH1 : Rat := ((640082356573977037456509605705293935312725448002592650050946781919908234938971686935228771657237 : Rat) / (231 * 2 ^ 312))
def q11EdgeS005G024082F04AtanH2 : Rat := ((2116357022171114032554121054090636771313983176581206215160566657614643293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G024082F04AtanH3 : Rat := ((999955479016728280279002839256864191870897246471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G024082F04AtanH4 : Rat := ((3307659717393466055331959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G024082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082F04AtanP1 : Rat := ((1876254060751575012225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G024082F04AtanP2 : Rat := ((3520329300486774936728276766001008899450625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G024082F04AtanP3 : Rat := ((6605032145221062988392045970535441123600758653754437280158890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G024082F04AtanP4 : Rat := ((12392718383865706144777347514752008765444821395452905111128241721235601471426812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G024082F04AtanP5 : Rat := ((23251888191478727119760296409103658917624248204925877551399573428437658732486933896888327073964271962890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G024082F04AtanP6 : Rat := ((43626449639403557313847319840245444817789407301245564367449909053286264119060882145507590387339996875392200671910246230712890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G024082F04AtanH6_exact : hsum (-q11EdgeS005G024082F04AtanDown ^ 2) 6 0 = q11EdgeS005G024082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge8 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (-1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082F04AtanH5_exact : hsum (-q11EdgeS005G024082F04AtanDown ^ 2) 5 1 = q11EdgeS005G024082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge8 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (-1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1876254060751575012225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH6)) = q11EdgeS005G024082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F04AtanDown ^ 2) 5 0 q11EdgeS005G024082F04AtanH6 q11EdgeS005G024082F04AtanH5 q11EdgeS005G024082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0c00b63e370e3b14 : q11EdgeS005G024082F04AtanH4 = N3.frac (3307659717393466055331959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanH4_exact : hsum (-q11EdgeS005G024082F04AtanDown ^ 2) 4 2 = q11EdgeS005G024082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge8 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (-1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F04AtanH4 = N3.frac (3307659717393466055331959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0c00b63e370e3b14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1876254060751575012225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1876254060751575012225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH5) = N3.frac (-1876254060751575012225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1876254060751575012225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307659717393466055331959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH5)) = N3.frac (3307659717393466055331959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307659717393466055331959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307659717393466055331959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH5)) = q11EdgeS005G024082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F04AtanDown ^ 2) 4 1 q11EdgeS005G024082F04AtanH5 q11EdgeS005G024082F04AtanH4 q11EdgeS005G024082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0d117d09a525acdb : q11EdgeS005G024082F04AtanH3 = N3.frac (999955479016728280279002839256864191870897246471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanH3_exact : hsum (-q11EdgeS005G024082F04AtanDown ^ 2) 3 3 = q11EdgeS005G024082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge8 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (-1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F04AtanH3 = N3.frac (999955479016728280279002839256864191870897246471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d117d09a525acdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F04AtanH4 = N3.frac (3307659717393466055331959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0c00b63e370e3b14
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1876254060751575012225 : Int) * (3307659717393466055331959 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-689556664038210855147211890797197734650910975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH4) = N3.frac (-689556664038210855147211890797197734650910975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-689556664038210855147211890797197734650910975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999955479016728280279002839256864191870897246471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH4)) = N3.frac (999955479016728280279002839256864191870897246471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999955479016728280279002839256864191870897246471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999955479016728280279002839256864191870897246471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH4)) = q11EdgeS005G024082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F04AtanDown ^ 2) 3 2 q11EdgeS005G024082F04AtanH4 q11EdgeS005G024082F04AtanH3 q11EdgeS005G024082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5952b15f6c448e90 : q11EdgeS005G024082F04AtanH2 = N3.frac (2116357022171114032554121054090636771313983176581206215160566657614643293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanH2_exact : hsum (-q11EdgeS005G024082F04AtanDown ^ 2) 2 4 = q11EdgeS005G024082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge8 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (-1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F04AtanH2 = N3.frac (2116357022171114032554121054090636771313983176581206215160566657614643293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5952b15f6c448e90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F04AtanH3 = N3.frac (999955479016728280279002839256864191870897246471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0d117d09a525acdb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1876254060751575012225 : Int) * (999955479016728280279002839256864191870897246471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1876170528075922795156750298137413608191677369454568765898160663107975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH3) = N3.frac (-1876170528075922795156750298137413608191677369454568765898160663107975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1876170528075922795156750298137413608191677369454568765898160663107975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2116357022171114032554121054090636771313983176581206215160566657614643293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH3)) = N3.frac (2116357022171114032554121054090636771313983176581206215160566657614643293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2116357022171114032554121054090636771313983176581206215160566657614643293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2116357022171114032554121054090636771313983176581206215160566657614643293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH3)) = q11EdgeS005G024082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F04AtanDown ^ 2) 2 3 q11EdgeS005G024082F04AtanH3 q11EdgeS005G024082F04AtanH2 q11EdgeS005G024082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_51158b2c3de26f9b : q11EdgeS005G024082F04AtanH1 = N3.frac (640082356573977037456509605705293935312725448002592650050946781919908234938971686935228771657237) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanH1_exact : hsum (-q11EdgeS005G024082F04AtanDown ^ 2) 1 5 = q11EdgeS005G024082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge8 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (-1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F04AtanH1 = N3.frac (640082356573977037456509605705293935312725448002592650050946781919908234938971686935228771657237) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_51158b2c3de26f9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F04AtanH2 = N3.frac (2116357022171114032554121054090636771313983176581206215160566657614643293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5952b15f6c448e90
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1876254060751575012225 : Int) * (2116357022171114032554121054090636771313983176581206215160566657614643293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-794164691369732754622672284505553885873090537498105303228942227622930651995534500455097851385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH2) = N3.frac (-794164691369732754622672284505553885873090537498105303228942227622930651995534500455097851385) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-794164691369732754622672284505553885873090537498105303228942227622930651995534500455097851385 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (640082356573977037456509605705293935312725448002592650050946781919908234938971686935228771657237 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH2)) = N3.frac (640082356573977037456509605705293935312725448002592650050946781919908234938971686935228771657237) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (640082356573977037456509605705293935312725448002592650050946781919908234938971686935228771657237 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (640082356573977037456509605705293935312725448002592650050946781919908234938971686935228771657237 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH2)) = q11EdgeS005G024082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F04AtanDown ^ 2) 1 4 q11EdgeS005G024082F04AtanH2 q11EdgeS005G024082F04AtanH1 q11EdgeS005G024082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8c9b92e4ccf82f80 : q11EdgeS005G024082F04AtanH0 = N3.frac (193772767495586206220830562339448794698287066887967033400327568136384617591562934252888701518210205182403836192303748473) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanH0_exact : hsum (-q11EdgeS005G024082F04AtanDown ^ 2) 0 6 = q11EdgeS005G024082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge8 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (-1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F04AtanH0 = N3.frac (193772767495586206220830562339448794698287066887967033400327568136384617591562934252888701518210205182403836192303748473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c9b92e4ccf82f80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F04AtanH1 = N3.frac (640082356573977037456509605705293935312725448002592650050946781919908234938971686935228771657237) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_51158b2c3de26f9b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1876254060751575012225 : Int) * (640082356573977037456509605705293935312725448002592650050946781919908234938971686935228771657237 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-400319040245787337280547274058934133145888236886687779321621759738299298375319640160802585862659095491226543928240775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH1) = N3.frac (-400319040245787337280547274058934133145888236886687779321621759738299298375319640160802585862659095491226543928240775) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-400319040245787337280547274058934133145888236886687779321621759738299298375319640160802585862659095491226543928240775 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193772767495586206220830562339448794698287066887967033400327568136384617591562934252888701518210205182403836192303748473 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH1)) = N3.frac (193772767495586206220830562339448794698287066887967033400327568136384617591562934252888701518210205182403836192303748473) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193772767495586206220830562339448794698287066887967033400327568136384617591562934252888701518210205182403836192303748473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193772767495586206220830562339448794698287066887967033400327568136384617591562934252888701518210205182403836192303748473 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082F04AtanDown ^ 2)) * q11EdgeS005G024082F04AtanH1)) = q11EdgeS005G024082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F04AtanDown ^ 2) 0 5 q11EdgeS005G024082F04AtanH1 q11EdgeS005G024082F04AtanH0 q11EdgeS005G024082F04AtanH1_exact hBridge33
theorem q11EdgeS005G024082F04AtanP0_exact : (q11EdgeS005G024082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G024082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_33c1e0e252e9dca0 : q11EdgeS005G024082F04AtanP1 = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanP1_exact : (q11EdgeS005G024082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G024082F04AtanP1 = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_33c1e0e252e9dca0
  have hBridge2 : q11EdgeS005G024082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge10 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1876254060751575012225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F04AtanP0 * (q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1876254060751575012225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1876254060751575012225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F04AtanP0 * (q11EdgeS005G024082F04AtanDown ^ 2)) = q11EdgeS005G024082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04AtanDown ^ 2) 0 q11EdgeS005G024082F04AtanP0 q11EdgeS005G024082F04AtanP1 q11EdgeS005G024082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_00e9717f9b8a831c : q11EdgeS005G024082F04AtanP2 = N3.frac (3520329300486774936728276766001008899450625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanP2_exact : (q11EdgeS005G024082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G024082F04AtanP2 = N3.frac (3520329300486774936728276766001008899450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_00e9717f9b8a831c
  have hBridge2 : q11EdgeS005G024082F04AtanP1 = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_33c1e0e252e9dca0
  have hBridge3 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge10 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1876254060751575012225 : Int) * (1876254060751575012225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3520329300486774936728276766001008899450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F04AtanP1 * (q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (3520329300486774936728276766001008899450625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3520329300486774936728276766001008899450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3520329300486774936728276766001008899450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F04AtanP1 * (q11EdgeS005G024082F04AtanDown ^ 2)) = q11EdgeS005G024082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04AtanDown ^ 2) 1 q11EdgeS005G024082F04AtanP1 q11EdgeS005G024082F04AtanP2 q11EdgeS005G024082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4cc6ae2af1f00aa4 : q11EdgeS005G024082F04AtanP3 = N3.frac (6605032145221062988392045970535441123600758653754437280158890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanP3_exact : (q11EdgeS005G024082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G024082F04AtanP3 = N3.frac (6605032145221062988392045970535441123600758653754437280158890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4cc6ae2af1f00aa4
  have hBridge2 : q11EdgeS005G024082F04AtanP2 = N3.frac (3520329300486774936728276766001008899450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_00e9717f9b8a831c
  have hBridge3 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge10 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3520329300486774936728276766001008899450625 : Int) * (1876254060751575012225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6605032145221062988392045970535441123600758653754437280158890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F04AtanP2 * (q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (6605032145221062988392045970535441123600758653754437280158890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6605032145221062988392045970535441123600758653754437280158890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6605032145221062988392045970535441123600758653754437280158890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F04AtanP2 * (q11EdgeS005G024082F04AtanDown ^ 2)) = q11EdgeS005G024082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04AtanDown ^ 2) 2 q11EdgeS005G024082F04AtanP2 q11EdgeS005G024082F04AtanP3 q11EdgeS005G024082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0b7db30635d0f140 : q11EdgeS005G024082F04AtanP4 = N3.frac (12392718383865706144777347514752008765444821395452905111128241721235601471426812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanP4_exact : (q11EdgeS005G024082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G024082F04AtanP4 = N3.frac (12392718383865706144777347514752008765444821395452905111128241721235601471426812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b7db30635d0f140
  have hBridge2 : q11EdgeS005G024082F04AtanP3 = N3.frac (6605032145221062988392045970535441123600758653754437280158890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4cc6ae2af1f00aa4
  have hBridge3 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge10 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6605032145221062988392045970535441123600758653754437280158890625 : Int) * (1876254060751575012225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (12392718383865706144777347514752008765444821395452905111128241721235601471426812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F04AtanP3 * (q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (12392718383865706144777347514752008765444821395452905111128241721235601471426812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12392718383865706144777347514752008765444821395452905111128241721235601471426812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (12392718383865706144777347514752008765444821395452905111128241721235601471426812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F04AtanP3 * (q11EdgeS005G024082F04AtanDown ^ 2)) = q11EdgeS005G024082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04AtanDown ^ 2) 3 q11EdgeS005G024082F04AtanP3 q11EdgeS005G024082F04AtanP4 q11EdgeS005G024082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c969634078d2aa19 : q11EdgeS005G024082F04AtanP5 = N3.frac (23251888191478727119760296409103658917624248204925877551399573428437658732486933896888327073964271962890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanP5_exact : (q11EdgeS005G024082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G024082F04AtanP5 = N3.frac (23251888191478727119760296409103658917624248204925877551399573428437658732486933896888327073964271962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c969634078d2aa19
  have hBridge2 : q11EdgeS005G024082F04AtanP4 = N3.frac (12392718383865706144777347514752008765444821395452905111128241721235601471426812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0b7db30635d0f140
  have hBridge3 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge10 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12392718383865706144777347514752008765444821395452905111128241721235601471426812890625 : Int) * (1876254060751575012225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (23251888191478727119760296409103658917624248204925877551399573428437658732486933896888327073964271962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F04AtanP4 * (q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (23251888191478727119760296409103658917624248204925877551399573428437658732486933896888327073964271962890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23251888191478727119760296409103658917624248204925877551399573428437658732486933896888327073964271962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (23251888191478727119760296409103658917624248204925877551399573428437658732486933896888327073964271962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F04AtanP4 * (q11EdgeS005G024082F04AtanDown ^ 2)) = q11EdgeS005G024082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04AtanDown ^ 2) 4 q11EdgeS005G024082F04AtanP4 q11EdgeS005G024082F04AtanP5 q11EdgeS005G024082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_faa8903eeb48cce6 : q11EdgeS005G024082F04AtanP6 = N3.frac (43626449639403557313847319840245444817789407301245564367449909053286264119060882145507590387339996875392200671910246230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanP6_exact : (q11EdgeS005G024082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G024082F04AtanP6 = N3.frac (43626449639403557313847319840245444817789407301245564367449909053286264119060882145507590387339996875392200671910246230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_faa8903eeb48cce6
  have hBridge2 : q11EdgeS005G024082F04AtanP5 = N3.frac (23251888191478727119760296409103658917624248204925877551399573428437658732486933896888327073964271962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c969634078d2aa19
  have hBridge3 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-43315748415 : Int) * (-43315748415 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1876254060751575012225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F04AtanDown ^ 2) = (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanDown) := pow_two q11EdgeS005G024082F04AtanDown
  have hBridge10 : (q11EdgeS005G024082F04AtanDown ^ 2) = N3.frac (1876254060751575012225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23251888191478727119760296409103658917624248204925877551399573428437658732486933896888327073964271962890625 : Int) * (1876254060751575012225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (43626449639403557313847319840245444817789407301245564367449909053286264119060882145507590387339996875392200671910246230712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F04AtanP5 * (q11EdgeS005G024082F04AtanDown ^ 2)) = N3.frac (43626449639403557313847319840245444817789407301245564367449909053286264119060882145507590387339996875392200671910246230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43626449639403557313847319840245444817789407301245564367449909053286264119060882145507590387339996875392200671910246230712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (43626449639403557313847319840245444817789407301245564367449909053286264119060882145507590387339996875392200671910246230712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F04AtanP5 * (q11EdgeS005G024082F04AtanDown ^ 2)) = q11EdgeS005G024082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F04AtanDown ^ 2) 5 q11EdgeS005G024082F04AtanP5 q11EdgeS005G024082F04AtanP6 q11EdgeS005G024082F04AtanP5_exact hBridge19
def q11EdgeS005G024082F04AtanSeries : QI := ⟨((-32977792319125425996265851428116705825117894001053880657024128028028072159541437423057476595915711146505247234840537575613693329234003865257810107788208115 : Rat) / (1001 * 2 ^ 507)), ((-32977792318743681086664482496457223173517221888734716655141984025812750991133017709048577329972773503935048547584874701925870661895479158761001197437671437 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS005G024082F04AtanShifted : QI := ⟨((33268662315446597188266384687526369457167551940328993226010767337356898450885686993498475972461535829003012724009475780786831967990160877624283667550904660726379682962033 : Rat) / (477313995361328125 * 2 ^ 507)), ((33268662315628627346519193694826038905372914284722445512841942105025685824954066408453492169701608997426839870556187592511819134140404989664491953666531513373337917351311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G024082F04AtanPositive : QI := ⟨((280877564063230109225379794855865671936226380609102513225870383289296920975511179530790837633085491581548268989006707025682479035615075905071616064706609547600578637175409 : Rat) / (477313995361328125 * 2 ^ 507)), ((280877564063412139384632562358802560015987896178143312543758949014024151908622764103053052905704312073409032586486716585609381964342128986557694246391826023796847740741007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G024082F04AtanValue : QI := ⟨((772102414791 : Rat) / 549755813888), ((96512801849 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_7dcb9c92a96d071d : q11EdgeS005G024082F04AtanSeries.lo = N3.frac (-32977792319125425996265851428116705825117894001053880657024128028028072159541437423057476595915711146505247234840537575613693329234003865257810107788208115) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02968b140003dbcc : q11EdgeS005G024082F04AtanSeries.hi = N3.frac (-32977792318743681086664482496457223173517221888734716655141984025812750991133017709048577329972773503935048547584874701925870661895479158761001197437671437) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanSeries_exact : atser q11EdgeS005G024082F04AtanRatio = q11EdgeS005G024082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082F04AtanRatio q11EdgeS005G024082F04AtanDown q11EdgeS005G024082F04AtanUp q11EdgeS005G024082F04AtanH0 q11EdgeS005G024082F04AtanP6 q11EdgeS005G024082F04AtanSeries
    q11EdgeS005G024082F04AtanDown_exact q11EdgeS005G024082F04AtanUp_exact q11EdgeS005G024082F04AtanH0_exact q11EdgeS005G024082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F04AtanDown = N3.frac (-43315748415) (549755813888) := by simp only [q11EdgeS005G024082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082F04AtanUp = N3.frac (-86631496829) (1099511627776) := by simp only [q11EdgeS005G024082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082F04AtanH0 = N3.frac (193772767495586206220830562339448794698287066887967033400327568136384617591562934252888701518210205182403836192303748473) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c9b92e4ccf82f80
  have hBridge7 : q11EdgeS005G024082F04AtanP6 = N3.frac (43626449639403557313847319840245444817789407301245564367449909053286264119060882145507590387339996875392200671910246230712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_faa8903eeb48cce6
  have hInt8 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-43315748415 : Int) * 1 < (0 : Int) * 549755813888 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-43315748415 : Int) * (193772767495586206220830562339448794698287066887967033400327568136384617591562934252888701518210205182403836192303748473 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-8393412446517101731605804570638537820925988420767457009582490919984406503272123286737312981958821788766533753436700728117908420295 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanH0) = N3.frac (-8393412446517101731605804570638537820925988420767457009582490919984406503272123286737312981958821788766533753436700728117908420295) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G024082F04AtanDown) = N3.frac (43315748415) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-43315748415) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (43315748415 : Int) * (43626449639403557313847319840245444817789407301245564367449909053286264119060882145507590387339996875392200671910246230712890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1889712316820071959262643701922109679577131483112716982275148875666778645556482777082772207690891705721374668757658183190261616409912109375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G024082F04AtanDown) * q11EdgeS005G024082F04AtanP6) = N3.frac (1889712316820071959262643701922109679577131483112716982275148875666778645556482777082772207690891705721374668757658183190261616409912109375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1889712316820071959262643701922109679577131483112716982275148875666778645556482777082772207690891705721374668757658183190261616409912109375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1889712316820071959262643701922109679577131483112716982275148875666778645556482777082772207690891705721374668757658183190261616409912109375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G024082F04AtanDown) * q11EdgeS005G024082F04AtanP6) / (13 : Rat)) = N3.frac (1889712316820071959262643701922109679577131483112716982275148875666778645556482777082772207690891705721374668757658183190261616409912109375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-8393412446517101731605804570638537820925988420767457009582490919984406503272123286737312981958821788766533753436700728117908420295 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1889712316820071959262643701922109679577131483112716982275148875666778645556482777082772207690891705721374668757658183190261616409912109375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-32977792319125425996265851428116705825117894001053880657024128028028072159541437423057476595915711146505247234840537575613693329234003865257810107788208115 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanH0) - (((-q11EdgeS005G024082F04AtanDown) * q11EdgeS005G024082F04AtanP6) / (13 : Rat))) = N3.frac (-32977792319125425996265851428116705825117894001053880657024128028028072159541437423057476595915711146505247234840537575613693329234003865257810107788208115) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-8393412446517101731605804570638537820925988420767457009582490919984406503272123286737312981958821788766533753436700728117908420295 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1889712316820071959262643701922109679577131483112716982275148875666778645556482777082772207690891705721374668757658183190261616409912109375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-32977792319125134980569061137034979377987797996163225778775728669612801786614584739146060897568040399585262837517856483914704649873792564968882981323364365 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanH0) + (((-q11EdgeS005G024082F04AtanDown) * q11EdgeS005G024082F04AtanP6) / (13 : Rat))) = N3.frac (-32977792319125134980569061137034979377987797996163225778775728669612801786614584739146060897568040399585262837517856483914704649873792564968882981323364365) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-86631496829 : Int) * 549755813888 - (-43315748415 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge44 : (q11EdgeS005G024082F04AtanUp - q11EdgeS005G024082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-32977792319125134980569061137034979377987797996163225778775728669612801786614584739146060897568040399585262837517856483914704649873792564968882981323364365 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-32977792318743681086664482496457223173517221888734716655141984025812750991133017709048577329972773503935048547584874701925870661895479158761001197437671437 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanH0) + (((-q11EdgeS005G024082F04AtanDown) * q11EdgeS005G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G024082F04AtanUp - q11EdgeS005G024082F04AtanDown)) = N3.frac (-32977792318743681086664482496457223173517221888734716655141984025812750991133017709048577329972773503935048547584874701925870661895479158761001197437671437) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G024082F04AtanSeries.lo = N3.frac (-32977792319125425996265851428116705825117894001053880657024128028028072159541437423057476595915711146505247234840537575613693329234003865257810107788208115) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7dcb9c92a96d071d
  have hBridge53 : q11EdgeS005G024082F04AtanSeries.hi = N3.frac (-32977792318743681086664482496457223173517221888734716655141984025812750991133017709048577329972773503935048547584874701925870661895479158761001197437671437) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02968b140003dbcc
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-32977792319125425996265851428116705825117894001053880657024128028028072159541437423057476595915711146505247234840537575613693329234003865257810107788208115 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-32977792319125425996265851428116705825117894001053880657024128028028072159541437423057476595915711146505247234840537575613693329234003865257810107788208115 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanH0) - (((-q11EdgeS005G024082F04AtanDown) * q11EdgeS005G024082F04AtanP6) / (13 : Rat))) = q11EdgeS005G024082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-32977792318743681086664482496457223173517221888734716655141984025812750991133017709048577329972773503935048547584874701925870661895479158761001197437671437 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-32977792318743681086664482496457223173517221888734716655141984025812750991133017709048577329972773503935048547584874701925870661895479158761001197437671437 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G024082F04AtanDown * q11EdgeS005G024082F04AtanH0) + (((-q11EdgeS005G024082F04AtanDown) * q11EdgeS005G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G024082F04AtanUp - q11EdgeS005G024082F04AtanDown)) = q11EdgeS005G024082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_19065325df327339 : q11EdgeS005G024082F04AtanShifted.lo = N3.frac (33268662315446597188266384687526369457167551940328993226010767337356898450885686993498475972461535829003012724009475780786831967990160877624283667550904660726379682962033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe7ef860c931e371 : q11EdgeS005G024082F04AtanShifted.hi = N3.frac (33268662315628627346519193694826038905372914284722445512841942105025685824954066408453492169701608997426839870556187592511819134140404989664491953666531513373337917351311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanShifted_exact : atanS q11EdgeS005G024082F04AtanReduced = q11EdgeS005G024082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082F04AtanReduced q11EdgeS005G024082F04AtanRatio q11EdgeS005G024082F04AtanIndex q11EdgeS005G024082F04AtanSeries q11EdgeS005G024082F04AtanShifted
    q11EdgeS005G024082F04AtanIndex_exact q11EdgeS005G024082F04AtanRatio_exact q11EdgeS005G024082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082F04AtanSeries.lo = N3.frac (-32977792319125425996265851428116705825117894001053880657024128028028072159541437423057476595915711146505247234840537575613693329234003865257810107788208115) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7dcb9c92a96d071d
  have hBridge9 : q11EdgeS005G024082F04AtanSeries.hi = N3.frac (-32977792318743681086664482496457223173517221888734716655141984025812750991133017709048577329972773503935048547584874701925870661895479158761001197437671437) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02968b140003dbcc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-32977792319125425996265851428116705825117894001053880657024128028028072159541437423057476595915711146505247234840537575613693329234003865257810107788208115 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (33268662315446597188266384687526369457167551940328993226010767337356898450885686993498475972461535829003012724009475780786831967990160877624283667550904660726379682962033 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G024082F04AtanSeries.lo) = N3.frac (33268662315446597188266384687526369457167551940328993226010767337356898450885686993498475972461535829003012724009475780786831967990160877624283667550904660726379682962033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-32977792318743681086664482496457223173517221888734716655141984025812750991133017709048577329972773503935048547584874701925870661895479158761001197437671437 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (33268662315628627346519193694826038905372914284722445512841942105025685824954066408453492169701608997426839870556187592511819134140404989664491953666531513373337917351311 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G024082F04AtanSeries.hi) = N3.frac (33268662315628627346519193694826038905372914284722445512841942105025685824954066408453492169701608997426839870556187592511819134140404989664491953666531513373337917351311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082F04AtanShifted.lo = N3.frac (33268662315446597188266384687526369457167551940328993226010767337356898450885686993498475972461535829003012724009475780786831967990160877624283667550904660726379682962033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19065325df327339
  have hBridge21 : q11EdgeS005G024082F04AtanShifted.hi = N3.frac (33268662315628627346519193694826038905372914284722445512841942105025685824954066408453492169701608997426839870556187592511819134140404989664491953666531513373337917351311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe7ef860c931e371
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (33268662315446597188266384687526369457167551940328993226010767337356898450885686993498475972461535829003012724009475780786831967990160877624283667550904660726379682962033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (33268662315446597188266384687526369457167551940328993226010767337356898450885686993498475972461535829003012724009475780786831967990160877624283667550904660726379682962033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G024082F04AtanSeries.lo) = q11EdgeS005G024082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (33268662315628627346519193694826038905372914284722445512841942105025685824954066408453492169701608997426839870556187592511819134140404989664491953666531513373337917351311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (33268662315628627346519193694826038905372914284722445512841942105025685824954066408453492169701608997426839870556187592511819134140404989664491953666531513373337917351311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G024082F04AtanSeries.hi) = q11EdgeS005G024082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_09c1f1ba9259b28c : q11EdgeS005G024082F04AtanPositive.lo = N3.frac (280877564063230109225379794855865671936226380609102513225870383289296920975511179530790837633085491581548268989006707025682479035615075905071616064706609547600578637175409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce2d332c79117bc6 : q11EdgeS005G024082F04AtanPositive.hi = N3.frac (280877564063412139384632562358802560015987896178143312543758949014024151908622764103053052905704312073409032586486716585609381964342128986557694246391826023796847740741007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F04AtanPositive_exact : atanP q11EdgeS005G024082F04AtanMagnitude = q11EdgeS005G024082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082F04AtanMagnitude q11EdgeS005G024082F04AtanReduced q11EdgeS005G024082F04AtanShifted q11EdgeS005G024082F04AtanPositive
    q11EdgeS005G024082F04AtanReduced_exact q11EdgeS005G024082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F04AtanMagnitude = N3.frac (170525664939847286531869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 28631571051950000000000 < (170525664939847286531869 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G024082F04AtanShifted.lo = N3.frac (33268662315446597188266384687526369457167551940328993226010767337356898450885686993498475972461535829003012724009475780786831967990160877624283667550904660726379682962033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_19065325df327339
  have hBridge24 : q11EdgeS005G024082F04AtanShifted.hi = N3.frac (33268662315628627346519193694826038905372914284722445512841942105025685824954066408453492169701608997426839870556187592511819134140404989664491953666531513373337917351311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe7ef860c931e371
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (33268662315628627346519193694826038905372914284722445512841942105025685824954066408453492169701608997426839870556187592511819134140404989664491953666531513373337917351311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (280877564063230109225379794855865671936226380609102513225870383289296920975511179530790837633085491581548268989006707025682479035615075905071616064706609547600578637175409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082F04AtanShifted.hi) = N3.frac (280877564063230109225379794855865671936226380609102513225870383289296920975511179530790837633085491581548268989006707025682479035615075905071616064706609547600578637175409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (33268662315446597188266384687526369457167551940328993226010767337356898450885686993498475972461535829003012724009475780786831967990160877624283667550904660726379682962033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (280877564063412139384632562358802560015987896178143312543758949014024151908622764103053052905704312073409032586486716585609381964342128986557694246391826023796847740741007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082F04AtanShifted.lo) = N3.frac (280877564063412139384632562358802560015987896178143312543758949014024151908622764103053052905704312073409032586486716585609381964342128986557694246391826023796847740741007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G024082F04AtanPositive.lo = N3.frac (280877564063230109225379794855865671936226380609102513225870383289296920975511179530790837633085491581548268989006707025682479035615075905071616064706609547600578637175409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09c1f1ba9259b28c
  have hBridge46 : q11EdgeS005G024082F04AtanPositive.hi = N3.frac (280877564063412139384632562358802560015987896178143312543758949014024151908622764103053052905704312073409032586486716585609381964342128986557694246391826023796847740741007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce2d332c79117bc6
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (280877564063230109225379794855865671936226380609102513225870383289296920975511179530790837633085491581548268989006707025682479035615075905071616064706609547600578637175409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (280877564063230109225379794855865671936226380609102513225870383289296920975511179530790837633085491581548268989006707025682479035615075905071616064706609547600578637175409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082F04AtanShifted.hi) = q11EdgeS005G024082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (280877564063412139384632562358802560015987896178143312543758949014024151908622764103053052905704312073409032586486716585609381964342128986557694246391826023796847740741007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (280877564063412139384632562358802560015987896178143312543758949014024151908622764103053052905704312073409032586486716585609381964342128986557694246391826023796847740741007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082F04AtanShifted.lo) = q11EdgeS005G024082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G024082F04AtanValue_exact : atanI q11EdgeS005G024082F04AtanArgument = q11EdgeS005G024082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082F04AtanArgument q11EdgeS005G024082F04AtanMagnitude q11EdgeS005G024082F04AtanPositive q11EdgeS005G024082F04AtanValue
    q11EdgeS005G024082F04AtanMagnitude_exact q11EdgeS005G024082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F04AtanArgument = N3.frac (170525664939847286531869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28631571051950000000000 ≤ (170525664939847286531869 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G024082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F04AtanPositive.lo = N3.frac (280877564063230109225379794855865671936226380609102513225870383289296920975511179530790837633085491581548268989006707025682479035615075905071616064706609547600578637175409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09c1f1ba9259b28c
  have hBridge10 : q11EdgeS005G024082F04AtanPositive.hi = N3.frac (280877564063412139384632562358802560015987896178143312543758949014024151908622764103053052905704312073409032586486716585609381964342128986557694246391826023796847740741007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce2d332c79117bc6
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1544204829582 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (280877564063230109225379794855865671936226380609102513225870383289296920975511179530790837633085491581548268989006707025682479035615075905071616064706609547600578637175409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11000495122645147786559423721856585150883458133678901878516656971838301070988451016957059916546467249692721483964549415670494823264091168571145568727172440225656428560384 rfl
  have hInt13 : (280877564063230109225379794855865671936226380609102513225870383289296920975511179530790837633085491581548268989006707025682479035615075905071616064706609547600578637175409 : Int) * 1099511627776 < ((1544204829582 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188991204004798578524671221207612821060594733278009809930124374489601514004761013670430230270113082390690431031397244473503484290653833541291028266536827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS005G024082F04AtanPositive.lo) = N3.frac (1544204829582) 1099511627776 := root129_rdn_cert (1544204829582 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1544204829584 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (280877564063412139384632562358802560015987896178143312543758949014024151908622764103053052905704312073409032586486716585609381964342128986557694246391826023796847740741007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11153072699536326462341451966902084136221435689797565442674442368976215685955999426416691108860059820880531823873214265520360941660757085819610310957771359772639003410431 rfl
  have hInt17 : (280877564063412139384632562358802560015987896178143312543758949014024151908622764103053052905704312073409032586486716585609381964342128986557694246391826023796847740741007 : Int) * 1099511627776 ≤ (1544204829584 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188838626427907399848889192962567322075256755721891146365966589092463599389793465260970599077799489819502620691488579623653618172257167624042563524306228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS005G024082F04AtanPositive.hi) = N3.frac (1544204829584) 1099511627776 := root129_rup_cert (1544204829584 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G024082F04AtanValue.lo = N3.frac (772102414791) (549755813888) := by simp only [q11EdgeS005G024082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G024082F04AtanValue.hi = N3.frac (96512801849) (68719476736) := by simp only [q11EdgeS005G024082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1544204829582 : Int) * 549755813888 = (772102414791 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G024082F04AtanPositive.lo) = q11EdgeS005G024082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1544204829584 : Int) * 68719476736 = (96512801849 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G024082F04AtanPositive.hi) = q11EdgeS005G024082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G024082F04 : EV := ⟨⟨((4124602281879 : Rat) / 1099511627776), ((4124602282885 : Rat) / 1099511627776)⟩, ⟨((1717383465741 : Rat) / 1099511627776), ((3434766931909 : Rat) / 2199023255552)⟩, ⟨((772102414791 : Rat) / 549755813888), ((96512801849 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G024082F04AtU_exact : edge q11EdgeS005G024082F04U q11EdgeS005G024082Y = q11EdgeS005G024082F04 := by
  refine q11Edge082_exact q11EdgeS005G024082F04U q11EdgeS005G024082Y q11EdgeS005G024082F04LogArgument q11EdgeS005G024082F04AtanArgument q11EdgeS005G024082F04LogValue q11EdgeS005G024082F04AtanValue q11EdgeS005G024082F04
    q11EdgeS005G024082F04LogArgument_exact q11EdgeS005G024082F04AtanArgument_exact q11EdgeS005G024082F04LogValue_exact q11EdgeS005G024082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F04U = N3.frac (170525664939847286531869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 36264348921754399405000 ≤ (170525664939847286531869 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G024082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082F04LogValue.lo = N3.frac (1717383465741) (549755813888) := by simp only [q11EdgeS005G024082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082F04LogValue.hi = N3.frac (3434766931909) (1099511627776) := by simp only [q11EdgeS005G024082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1717383465741 : Int) * (1099511627776 : Int) = (1717383465741 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.lo) = N3.frac (1717383465741) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3434766931909 : Int) * (2199023255552 : Int) = (3434766931909 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.hi) = N3.frac (3434766931909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082F04AtanValue.lo = N3.frac (772102414791) (549755813888) := by simp only [q11EdgeS005G024082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082F04AtanValue.hi = N3.frac (96512801849) (68719476736) := by simp only [q11EdgeS005G024082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1717383465741 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (617871837965 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.lo) - (1 : Rat)) = N3.frac (617871837965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (7974614662639002029496159174656000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (170525664939847286531869 : Int) * (617871837965 : Int) * (7974614662639002029496159174656000 : Int) = (21072601203317440819172777915321317 : Int) * 36264348921754399405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.lo) - (1 : Rat))) = N3.frac (21072601203317440819172777915321317) (7974614662639002029496159174656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (772102414791 : Int) * (31150838525933601677719371776 : Int) = (34541414294485448608425703125 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082F04AtanValue.lo) = N3.frac (34541414294485448608425703125) (31150838525933601677719371776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (7974614662639002029496159174656000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (7974614662639002029496159174656000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((21072601203317440819172777915321317 : Int) * 31150838525933601677719371776 + (34541414294485448608425703125 : Int) * 7974614662639002029496159174656000) * (7974614662639002029496159174656000 : Int) = (29915203262705715662929757915321317 : Int) * 7974614662639002029496159174656000 * 31150838525933601677719371776 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F04AtanValue.lo)) = N3.frac (29915203262705715662929757915321317) (7974614662639002029496159174656000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3434766931909 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1235743676357 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.hi) - (1 : Rat)) = N3.frac (1235743676357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (170525664939847286531869 : Int) * (1235743676357 : Int) * (79746146626390020294961591746560000 : Int) = (210726012105988867121042570502321233 : Int) * 36264348921754399405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.hi) - (1 : Rat))) = N3.frac (210726012105988867121042570502321233) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3893854815741700209714921472 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (96512801849 : Int) * (3893854815741700209714921472 : Int) = (4317676786816273179774296875 : Int) * 7252869784350879881 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082F04AtanValue.hi) = N3.frac (4317676786816273179774296875) (3893854815741700209714921472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3893854815741700209714921472 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((210726012105988867121042570502321233 : Int) * 3893854815741700209714921472 + (4317676786816273179774296875 : Int) * 79746146626390020294961591746560000) * (79746146626390020294961591746560000 : Int) = (299152032699986141842820170502321233 : Int) * 79746146626390020294961591746560000 * 3893854815741700209714921472 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F04AtanValue.hi)) = N3.frac (299152032699986141842820170502321233) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (7974614662639002029496159174656000 : Nat) := by decide +kernel
  have hInt79 : (4124602281879 : Int) * 7974614662639002029496159174656000 ≤ (29915203262705715662929757915321317 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (29915203262705715662929757915321317 : Int) * 1099511627776 < ((4124602281879 : Int)+1) * 7974614662639002029496159174656000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F04AtanValue.lo))) = N3.frac (4124602281879) 1099511627776 := root129_rdn_cert (4124602281879 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (79746146626390020294961591746560000 : Nat) := by decide +kernel
  have hInt83 : ((4124602282885 : Int)-1) * 79746146626390020294961591746560000 < (299152032699986141842820170502321233 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (299152032699986141842820170502321233 : Int) * 1099511627776 ≤ (4124602282885 : Int) * 79746146626390020294961591746560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F04AtanValue.hi))) = N3.frac (4124602282885) 1099511627776 := root129_rup_cert (4124602282885 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082F04.g.lo = N3.frac (4124602281879) (1099511627776) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4124602281879 : Int) * 1099511627776 = (4124602281879 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F04AtanValue.lo))) = q11EdgeS005G024082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082F04.g.hi = N3.frac (4124602282885) (1099511627776) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4124602282885 : Int) * 1099511627776 = (4124602282885 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F04AtanValue.hi))) = q11EdgeS005G024082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082F04.l.lo = N3.frac (1717383465741) (1099511627776) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1717383465741 : Int) * 1099511627776 = (1717383465741 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.lo) = q11EdgeS005G024082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082F04.l.hi = N3.frac (3434766931909) (2199023255552) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3434766931909 : Int) * 2199023255552 = (3434766931909 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F04LogValue.hi) = q11EdgeS005G024082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082F04.a.lo = N3.frac (772102414791) (549755813888) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (772102414791 : Int) * 549755813888 = (772102414791 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082F04AtanValue.lo = q11EdgeS005G024082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082F04.a.hi = N3.frac (96512801849) (68719476736) := by simp only [q11EdgeS005G024082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (96512801849 : Int) * 68719476736 = (96512801849 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082F04AtanValue.hi = q11EdgeS005G024082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082F04_exact : edge (q11EdgeS005G024082X + frequencyEdge 4) q11EdgeS005G024082Y = q11EdgeS005G024082F04 := by
  rw [q11EdgeS005G024082F04U_exact]
  exact q11EdgeS005G024082F04AtU_exact

end Li2Lean.P0.Q11Data
end
