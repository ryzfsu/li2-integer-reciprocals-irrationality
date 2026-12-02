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

def q11EdgeS005G024082F02U : Rat := ((97996967096338487721869 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082F02LogArgument : Rat := ((10423172420983709443099709859182704065500853161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082F02AtanArgument : Rat := ((97996967096338487721869 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082F02U_exact : q11EdgeS005G024082X + frequencyEdge 2 = q11EdgeS005G024082F02U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 2 + (5 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (97996967096338487721869 : Int) * 36264348921754399405000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X + frequencyEdge 2) = N3.frac (97996967096338487721869) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082F02U = N3.frac (97996967096338487721869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (97996967096338487721869 : Int) * 36264348921754399405000 = (97996967096338487721869 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X + frequencyEdge 2) = q11EdgeS005G024082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082F02LogArgument_exact : q11EdgeS005G024082F02U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082F02LogArgument := by
  have hBridge1 : q11EdgeS005G024082F02U = N3.frac (97996967096338487721869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (97996967096338487721869 : Int) * (97996967096338487721869 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (9603405560080848213500907359182704065500853161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F02U * q11EdgeS005G024082F02U) = N3.frac (9603405560080848213500907359182704065500853161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02U ^ 2) = (q11EdgeS005G024082F02U * q11EdgeS005G024082F02U) := pow_two q11EdgeS005G024082F02U
  have hBridge8 : (q11EdgeS005G024082F02U ^ 2) = N3.frac (9603405560080848213500907359182704065500853161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9603405560080848213500907359182704065500853161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (10423172420983709443099709859182704065500853161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082F02U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (10423172420983709443099709859182704065500853161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082F02LogArgument = N3.frac (10423172420983709443099709859182704065500853161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10423172420983709443099709859182704065500853161 : Int) * 1315103002718749470738998702472264354025000000 = (10423172420983709443099709859182704065500853161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082F02U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082F02AtanArgument_exact : q11EdgeS005G024082F02U / q11EdgeS005G024082Y = q11EdgeS005G024082F02AtanArgument := by
  have hBridge1 : q11EdgeS005G024082F02U = N3.frac (97996967096338487721869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (97996967096338487721869 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (97996967096338487721869 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F02U / q11EdgeS005G024082Y) = N3.frac (97996967096338487721869) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082F02AtanArgument = N3.frac (97996967096338487721869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (97996967096338487721869 : Int) * 28631571051950000000000 = (97996967096338487721869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082F02U / q11EdgeS005G024082Y) = q11EdgeS005G024082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082F02LogK : Int := 3
def q11EdgeS005G024082F02LogDown : Rat := ((68081640109 : Rat) / 68719476736)
def q11EdgeS005G024082F02LogUp : Rat := ((1089306241745 : Rat) / 1099511627776)
def q11EdgeS005G024082F02LogY : Rat := ((-637836627 : Rat) / 136801116845)
theorem q11EdgeS005G024082F02LogK_exact : logRed q11EdgeS005G024082F02LogArgument = q11EdgeS005G024082F02LogK := by
  have hBridge1 : q11EdgeS005G024082F02LogArgument = N3.frac (10423172420983709443099709859182704065500853161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-627794408032581961990847085841865383747603559 : Int) * 10423172420983709443099709859182704065500853161 + (4975739045782128211907202209270647019539189268 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082F02LogArgument.num = (10423172420983709443099709859182704065500853161 : Int) ∧ q11EdgeS005G024082F02LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (-627794408032581961990847085841865383747603559) (4975739045782128211907202209270647019539189268) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 152 ≤ 10423172420983709443099709859182704065500853161 := by decide +kernel
  have hInt6 : (10423172420983709443099709859182704065500853161 : Nat) < 2 ^ (152 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 10423172420983709443099709859182704065500853161 = 152 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hInt9 : (1315103002718749470738998702472264354025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1315103002718749470738998702472264354025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10520824021749995765911989619778114832200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10423172420983709443099709859182704065500853161 : Int) * 1 * (10520824021749995765911989619778114832200000000 : Int) = (10423172420983709443099709859182704065500853161 : Int) * 1315103002718749470738998702472264354025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F02LogArgument / pow2z (3 : Int)) = N3.frac (10423172420983709443099709859182704065500853161) (10520824021749995765911989619778114832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10520824021749995765911989619778114832200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (10423172420983709443099709859182704065500853161 : Int) * 3 ≤ (4 : Int) * 10520824021749995765911989619778114832200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082F02LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (10520824021749995765911989619778114832200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 10520824021749995765911989619778114832200000000 ≤ (10423172420983709443099709859182704065500853161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082F02LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (152 : Int) - 149 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082F02LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 10423172420983709443099709859182704065500853161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082F02LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G024082F02LogDown_exact : rdn (q11EdgeS005G024082F02LogArgument / pow2z q11EdgeS005G024082F02LogK) = q11EdgeS005G024082F02LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G024082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F02LogArgument = N3.frac (10423172420983709443099709859182704065500853161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10520824021749995765911989619778114832200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10423172420983709443099709859182704065500853161 : Int) * 1 * (10520824021749995765911989619778114832200000000 : Int) = (10423172420983709443099709859182704065500853161 : Int) * 1315103002718749470738998702472264354025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F02LogArgument / pow2z q11EdgeS005G024082F02LogK) = N3.frac (10423172420983709443099709859182704065500853161) (10520824021749995765911989619778114832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10520824021749995765911989619778114832200000000 : Nat) := by decide +kernel
  have hInt17 : (1089306241744 : Int) * 10520824021749995765911989619778114832200000000 ≤ (10423172420983709443099709859182704065500853161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10423172420983709443099709859182704065500853161 : Int) * 1099511627776 < ((1089306241744 : Int)+1) * 10520824021749995765911989619778114832200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082F02LogArgument / pow2z q11EdgeS005G024082F02LogK)) = N3.frac (1089306241744) 1099511627776 := root129_rdn_cert (1089306241744 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082F02LogDown = N3.frac (68081640109) (68719476736) := by simp only [q11EdgeS005G024082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1089306241744 : Int) * 68719476736 = (68081640109 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082F02LogArgument / pow2z q11EdgeS005G024082F02LogK)) = q11EdgeS005G024082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082F02LogUp_exact : rup (q11EdgeS005G024082F02LogArgument / pow2z q11EdgeS005G024082F02LogK) = q11EdgeS005G024082F02LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082F02LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G024082F02LogK]
  have hBridge8 : pow2z q11EdgeS005G024082F02LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F02LogArgument = N3.frac (10423172420983709443099709859182704065500853161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10520824021749995765911989619778114832200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10423172420983709443099709859182704065500853161 : Int) * 1 * (10520824021749995765911989619778114832200000000 : Int) = (10423172420983709443099709859182704065500853161 : Int) * 1315103002718749470738998702472264354025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F02LogArgument / pow2z q11EdgeS005G024082F02LogK) = N3.frac (10423172420983709443099709859182704065500853161) (10520824021749995765911989619778114832200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10520824021749995765911989619778114832200000000 : Nat) := by decide +kernel
  have hInt17 : ((1089306241745 : Int)-1) * 10520824021749995765911989619778114832200000000 < (10423172420983709443099709859182704065500853161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (10423172420983709443099709859182704065500853161 : Int) * 1099511627776 ≤ (1089306241745 : Int) * 10520824021749995765911989619778114832200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082F02LogArgument / pow2z q11EdgeS005G024082F02LogK)) = N3.frac (1089306241745) 1099511627776 := root129_rup_cert (1089306241745 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082F02LogUp = N3.frac (1089306241745) (1099511627776) := by simp only [q11EdgeS005G024082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1089306241745 : Int) * 1099511627776 = (1089306241745 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082F02LogArgument / pow2z q11EdgeS005G024082F02LogK)) = q11EdgeS005G024082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082F02LogY_exact : logCoordinate q11EdgeS005G024082F02LogDown = q11EdgeS005G024082F02LogY := by
  have hBridge1 : q11EdgeS005G024082F02LogDown = N3.frac (68081640109) (68719476736) := by simp only [q11EdgeS005G024082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((68081640109 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-637836627 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082F02LogDown - (1 : Rat)) = N3.frac (-637836627) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((68081640109 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (136801116845 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082F02LogDown + (1 : Rat)) = N3.frac (136801116845) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-637836627 : Int) * 68719476736 * (136801116845 : Int) = (-637836627 : Int) * 68719476736 * (136801116845 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082F02LogDown - (1 : Rat)) / (q11EdgeS005G024082F02LogDown + (1 : Rat))) = N3.frac (-637836627) (136801116845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082F02LogDown = ((q11EdgeS005G024082F02LogDown - (1 : Rat)) / (q11EdgeS005G024082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082F02LogDown = N3.frac (-637836627) (136801116845) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-637836627 : Int) * 136801116845 = (-637836627 : Int) * 136801116845 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082F02LogDown = q11EdgeS005G024082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082F02LogH0 : Rat := ((176762567879473431869851811077474836684590908582753377892233785656135157586503501333378606824971762513068996095868 : Rat) / 176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125)
def q11EdgeS005G024082F02LogH1 : Rat := ((9445251659151193642114598866879827859511843101974989351101395579181667495101744463816725901 : Rat) / 28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375)
def q11EdgeS005G024082F02LogH2 : Rat := ((100940469971756748403582374880477606593593094955467643471301470087648 : Rat) / 504694512900888148147995860911151323316384199119937950422618009953125)
def q11EdgeS005G024082F02LogH3 : Rat := ((3852641515780948580658610924594956399100229287 : Rat) / 26968034623767097508809844351191158917334948125)
def q11EdgeS005G024082F02LogH4 : Rat := ((205863662790497454928436 : Rat) / 1852740011433894932648475)
def q11EdgeS005G024082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082F02LogP1 : Rat := ((406835562742737129 : Rat) / 18714545570039342754025)
def q11EdgeS005G024082F02LogP2 : Rat := ((165515175112199599141621438795162641 : Rat) / 350234215893079188426101874690794271653700625)
def q11EdgeS005G024082F02LogP3 : Rat := ((67337459409234402941723658784877367788207561064397689 : Rat) / 6554474193518027898025920271573393809303690897661531823670363765625)
def q11EdgeS005G024082F02LogP4 : Rat := ((27395273192422097586299394499406805662451564846373915956879141642094881 : Rat) / 122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625)
def q11EdgeS005G024082F02LogP5 : Rat := ((11145371385730064771851210978831718453236067722844194136010781754338975232192019459536649 : Rat) / 2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625)
def q11EdgeS005G024082F02LogP6 : Rat := ((4534333439690290826428389076582380737938816668786255659475915299985126480356234485495937765600120348540721 : Rat) / 42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625)
theorem q11EdgeS005G024082F02LogH6_exact : hsum (q11EdgeS005G024082F02LogY ^ 2) 6 0 = q11EdgeS005G024082F02LogH6 := by
  have hBridge1 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge8 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082F02LogH5_exact : hsum (q11EdgeS005G024082F02LogY ^ 2) 5 1 = q11EdgeS005G024082F02LogH5 := by
  have hBridge1 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge8 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F02LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F02LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (406835562742737129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18714545570039342754025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH6)) = q11EdgeS005G024082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 5 0 q11EdgeS005G024082F02LogH6 q11EdgeS005G024082F02LogH5 q11EdgeS005G024082F02LogH6_exact hBridge32
theorem q11EdgeS005G024082F02LogH4_exact : hsum (q11EdgeS005G024082F02LogY ^ 2) 4 2 = q11EdgeS005G024082F02LogH4 := by
  have hBridge1 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge8 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F02LogH4 = N3.frac (205863662790497454928436) (1852740011433894932648475) := by simp only [q11EdgeS005G024082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F02LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F02LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (205860001270432770294275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (406835562742737129 : Int) * (1 : Int) * (205860001270432770294275 : Int) = (406835562742737129 : Int) * 18714545570039342754025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH5) = N3.frac (406835562742737129) (205860001270432770294275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (205860001270432770294275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1852740011433894932648475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 205860001270432770294275 + (406835562742737129 : Int) * 9) * (1852740011433894932648475 : Int) = (205863662790497454928436 : Int) * 9 * 205860001270432770294275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH5)) = N3.frac (205863662790497454928436) (1852740011433894932648475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1852740011433894932648475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1852740011433894932648475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (205863662790497454928436 : Int) * 1852740011433894932648475 = (205863662790497454928436 : Int) * 1852740011433894932648475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH5)) = q11EdgeS005G024082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 4 1 q11EdgeS005G024082F02LogH5 q11EdgeS005G024082F02LogH4 q11EdgeS005G024082F02LogH5_exact hBridge32
theorem q11EdgeS005G024082F02LogH3_exact : hsum (q11EdgeS005G024082F02LogY ^ 2) 3 3 = q11EdgeS005G024082F02LogH3 := by
  have hBridge1 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge8 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F02LogH3 = N3.frac (3852641515780948580658610924594956399100229287) (26968034623767097508809844351191158917334948125) := by simp only [q11EdgeS005G024082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F02LogH4 = N3.frac (205863662790497454928436) (1852740011433894932648475) := by simp only [q11EdgeS005G024082F02LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1852740011433894932648475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3852576374823871072687120621598736988190706875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (406835562742737129 : Int) * (205863662790497454928436 : Int) * (3852576374823871072687120621598736988190706875 : Int) = (9305851011072567355757570888487272788916 : Int) * 18714545570039342754025 * 1852740011433894932648475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH4) = N3.frac (9305851011072567355757570888487272788916) (3852576374823871072687120621598736988190706875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3852576374823871072687120621598736988190706875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (26968034623767097508809844351191158917334948125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3852576374823871072687120621598736988190706875 + (9305851011072567355757570888487272788916 : Int) * 7) * (26968034623767097508809844351191158917334948125 : Int) = (3852641515780948580658610924594956399100229287 : Int) * 7 * 3852576374823871072687120621598736988190706875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH4)) = N3.frac (3852641515780948580658610924594956399100229287) (26968034623767097508809844351191158917334948125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26968034623767097508809844351191158917334948125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (26968034623767097508809844351191158917334948125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3852641515780948580658610924594956399100229287 : Int) * 26968034623767097508809844351191158917334948125 = (3852641515780948580658610924594956399100229287 : Int) * 26968034623767097508809844351191158917334948125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH4)) = q11EdgeS005G024082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 3 2 q11EdgeS005G024082F02LogH4 q11EdgeS005G024082F02LogH3 q11EdgeS005G024082F02LogH4_exact hBridge32
theorem q11EdgeS005G024082F02LogH2_exact : hsum (q11EdgeS005G024082F02LogY ^ 2) 2 4 = q11EdgeS005G024082F02LogH2 := by
  have hBridge1 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge8 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F02LogH2 = N3.frac (100940469971756748403582374880477606593593094955467643471301470087648) (504694512900888148147995860911151323316384199119937950422618009953125) := by simp only [q11EdgeS005G024082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F02LogH3 = N3.frac (3852641515780948580658610924594956399100229287) (26968034623767097508809844351191158917334948125) := by simp only [q11EdgeS005G024082F02LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26968034623767097508809844351191158917334948125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (504694512900888148147995860911151323316384199119937950422618009953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (406835562742737129 : Int) * (3852641515780948580658610924594956399100229287 : Int) * (504694512900888148147995860911151323316384199119937950422618009953125 : Int) = (1567391579118773983202698247341930316255131480053386777868097023 : Int) * 18714545570039342754025 * 26968034623767097508809844351191158917334948125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH3) = N3.frac (1567391579118773983202698247341930316255131480053386777868097023) (504694512900888148147995860911151323316384199119937950422618009953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (504694512900888148147995860911151323316384199119937950422618009953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (504694512900888148147995860911151323316384199119937950422618009953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 504694512900888148147995860911151323316384199119937950422618009953125 + (1567391579118773983202698247341930316255131480053386777868097023 : Int) * 5) * (504694512900888148147995860911151323316384199119937950422618009953125 : Int) = (100940469971756748403582374880477606593593094955467643471301470087648 : Int) * 5 * 504694512900888148147995860911151323316384199119937950422618009953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH3)) = N3.frac (100940469971756748403582374880477606593593094955467643471301470087648) (504694512900888148147995860911151323316384199119937950422618009953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504694512900888148147995860911151323316384199119937950422618009953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (504694512900888148147995860911151323316384199119937950422618009953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (100940469971756748403582374880477606593593094955467643471301470087648 : Int) * 504694512900888148147995860911151323316384199119937950422618009953125 = (100940469971756748403582374880477606593593094955467643471301470087648 : Int) * 504694512900888148147995860911151323316384199119937950422618009953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH3)) = q11EdgeS005G024082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 2 3 q11EdgeS005G024082F02LogH3 q11EdgeS005G024082F02LogH2 q11EdgeS005G024082F02LogH3_exact hBridge32
theorem q11EdgeS005G024082F02LogH1_exact : hsum (q11EdgeS005G024082F02LogY ^ 2) 1 5 = q11EdgeS005G024082F02LogH1 := by
  have hBridge1 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge8 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F02LogH1 = N3.frac (9445251659151193642114598866879827859511843101974989351101395579181667495101744463816725901) (28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375) := by simp only [q11EdgeS005G024082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F02LogH2 = N3.frac (100940469971756748403582374880477606593593094955467643471301470087648) (504694512900888148147995860911151323316384199119937950422618009953125) := by simp only [q11EdgeS005G024082F02LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (504694512900888148147995860911151323316384199119937950422618009953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9445128460632480214067406474809747521822821160950822419554857846227211081568370798655078125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (406835562742737129 : Int) * (100940469971756748403582374880477606593593094955467643471301470087648 : Int) * (9445128460632480214067406474809747521822821160950822419554857846227211081568370798655078125 : Int) = (41066172904476015730797356693445896340647008055643848845910984818804511124555053882592 : Int) * 18714545570039342754025 * 504694512900888148147995860911151323316384199119937950422618009953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH2) = N3.frac (41066172904476015730797356693445896340647008055643848845910984818804511124555053882592) (9445128460632480214067406474809747521822821160950822419554857846227211081568370798655078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9445128460632480214067406474809747521822821160950822419554857846227211081568370798655078125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9445128460632480214067406474809747521822821160950822419554857846227211081568370798655078125 + (41066172904476015730797356693445896340647008055643848845910984818804511124555053882592 : Int) * 3) * (28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375 : Int) = (9445251659151193642114598866879827859511843101974989351101395579181667495101744463816725901 : Int) * 3 * 9445128460632480214067406474809747521822821160950822419554857846227211081568370798655078125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH2)) = N3.frac (9445251659151193642114598866879827859511843101974989351101395579181667495101744463816725901) (28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9445251659151193642114598866879827859511843101974989351101395579181667495101744463816725901 : Int) * 28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375 = (9445251659151193642114598866879827859511843101974989351101395579181667495101744463816725901 : Int) * 28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH2)) = q11EdgeS005G024082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 1 4 q11EdgeS005G024082F02LogH2 q11EdgeS005G024082F02LogH1 q11EdgeS005G024082F02LogH2_exact hBridge32
theorem q11EdgeS005G024082F02LogH0_exact : hsum (q11EdgeS005G024082F02LogY ^ 2) 0 6 = q11EdgeS005G024082F02LogH0 := by
  have hBridge1 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge8 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082F02LogH0 = N3.frac (176762567879473431869851811077474836684590908582753377892233785656135157586503501333378606824971762513068996095868) (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125) := by simp only [q11EdgeS005G024082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082F02LogH1 = N3.frac (9445251659151193642114598866879827859511843101974989351101395579181667495101744463816725901) (28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375) := by simp only [q11EdgeS005G024082F02LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (406835562742737129 : Int) * (9445251659151193642114598866879827859511843101974989351101395579181667495101744463816725901 : Int) * (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 : Int) = (1280888091332515802786987947026289535020244755478619929886236469961104245280511446953919197626723579962892743 : Int) * 18714545570039342754025 * 28335385381897440642202219424429242565468463482852467258664573538681633244705112395965234375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH1) = N3.frac (1280888091332515802786987947026289535020244755478619929886236469961104245280511446953919197626723579962892743) (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 + (1280888091332515802786987947026289535020244755478619929886236469961104245280511446953919197626723579962892743 : Int) * 1) * (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 : Int) = (176762567879473431869851811077474836684590908582753377892233785656135157586503501333378606824971762513068996095868 : Int) * 1 * 176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH1)) = N3.frac (176762567879473431869851811077474836684590908582753377892233785656135157586503501333378606824971762513068996095868) (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (176762567879473431869851811077474836684590908582753377892233785656135157586503501333378606824971762513068996095868 : Int) * 176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 = (176762567879473431869851811077474836684590908582753377892233785656135157586503501333378606824971762513068996095868 : Int) * 176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082F02LogY ^ 2) * q11EdgeS005G024082F02LogH1)) = q11EdgeS005G024082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 0 5 q11EdgeS005G024082F02LogH1 q11EdgeS005G024082F02LogH0 q11EdgeS005G024082F02LogH1_exact hBridge32
theorem q11EdgeS005G024082F02LogP0_exact : (q11EdgeS005G024082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082F02LogP0 := by
  have hBridge1 : q11EdgeS005G024082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082F02LogP1_exact : (q11EdgeS005G024082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082F02LogP1 := by
  have hBridge1 : q11EdgeS005G024082F02LogP1 = N3.frac (406835562742737129) (18714545570039342754025) := by simp only [q11EdgeS005G024082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F02LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F02LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge10 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (406835562742737129 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 1 * 18714545570039342754025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F02LogP0 * (q11EdgeS005G024082F02LogY ^ 2)) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (406835562742737129 : Int) * 18714545570039342754025 = (406835562742737129 : Int) * 18714545570039342754025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F02LogP0 * (q11EdgeS005G024082F02LogY ^ 2)) = q11EdgeS005G024082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 0 q11EdgeS005G024082F02LogP0 q11EdgeS005G024082F02LogP1 q11EdgeS005G024082F02LogP0_exact hBridge19
theorem q11EdgeS005G024082F02LogP2_exact : (q11EdgeS005G024082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082F02LogP2 := by
  have hBridge1 : q11EdgeS005G024082F02LogP2 = N3.frac (165515175112199599141621438795162641) (350234215893079188426101874690794271653700625) := by simp only [q11EdgeS005G024082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F02LogP1 = N3.frac (406835562742737129) (18714545570039342754025) := by simp only [q11EdgeS005G024082F02LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge10 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge9.trans hBridge8
  have hInt11 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (350234215893079188426101874690794271653700625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (406835562742737129 : Int) * (406835562742737129 : Int) * (350234215893079188426101874690794271653700625 : Int) = (165515175112199599141621438795162641 : Int) * 18714545570039342754025 * 18714545570039342754025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F02LogP1 * (q11EdgeS005G024082F02LogY ^ 2)) = N3.frac (165515175112199599141621438795162641) (350234215893079188426101874690794271653700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (350234215893079188426101874690794271653700625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (350234215893079188426101874690794271653700625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (165515175112199599141621438795162641 : Int) * 350234215893079188426101874690794271653700625 = (165515175112199599141621438795162641 : Int) * 350234215893079188426101874690794271653700625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F02LogP1 * (q11EdgeS005G024082F02LogY ^ 2)) = q11EdgeS005G024082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 1 q11EdgeS005G024082F02LogP1 q11EdgeS005G024082F02LogP2 q11EdgeS005G024082F02LogP1_exact hBridge19
theorem q11EdgeS005G024082F02LogP3_exact : (q11EdgeS005G024082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082F02LogP3 := by
  have hBridge1 : q11EdgeS005G024082F02LogP3 = N3.frac (67337459409234402941723658784877367788207561064397689) (6554474193518027898025920271573393809303690897661531823670363765625) := by simp only [q11EdgeS005G024082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F02LogP2 = N3.frac (165515175112199599141621438795162641) (350234215893079188426101874690794271653700625) := by simp only [q11EdgeS005G024082F02LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge10 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge9.trans hBridge8
  have hInt11 : (350234215893079188426101874690794271653700625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6554474193518027898025920271573393809303690897661531823670363765625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (165515175112199599141621438795162641 : Int) * (406835562742737129 : Int) * (6554474193518027898025920271573393809303690897661531823670363765625 : Int) = (67337459409234402941723658784877367788207561064397689 : Int) * 350234215893079188426101874690794271653700625 * 18714545570039342754025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F02LogP2 * (q11EdgeS005G024082F02LogY ^ 2)) = N3.frac (67337459409234402941723658784877367788207561064397689) (6554474193518027898025920271573393809303690897661531823670363765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6554474193518027898025920271573393809303690897661531823670363765625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6554474193518027898025920271573393809303690897661531823670363765625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (67337459409234402941723658784877367788207561064397689 : Int) * 6554474193518027898025920271573393809303690897661531823670363765625 = (67337459409234402941723658784877367788207561064397689 : Int) * 6554474193518027898025920271573393809303690897661531823670363765625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F02LogP2 * (q11EdgeS005G024082F02LogY ^ 2)) = q11EdgeS005G024082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 2 q11EdgeS005G024082F02LogP2 q11EdgeS005G024082F02LogP3 q11EdgeS005G024082F02LogP2_exact hBridge19
theorem q11EdgeS005G024082F02LogP4_exact : (q11EdgeS005G024082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082F02LogP4 := by
  have hBridge1 : q11EdgeS005G024082F02LogP4 = N3.frac (27395273192422097586299394499406805662451564846373915956879141642094881) (122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625) := by simp only [q11EdgeS005G024082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F02LogP3 = N3.frac (67337459409234402941723658784877367788207561064397689) (6554474193518027898025920271573393809303690897661531823670363765625) := by simp only [q11EdgeS005G024082F02LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge10 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge9.trans hBridge8
  have hInt11 : (6554474193518027898025920271573393809303690897661531823670363765625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67337459409234402941723658784877367788207561064397689 : Int) * (406835562742737129 : Int) * (122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625 : Int) = (27395273192422097586299394499406805662451564846373915956879141642094881 : Int) * 6554474193518027898025920271573393809303690897661531823670363765625 * 18714545570039342754025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F02LogP3 * (q11EdgeS005G024082F02LogY ^ 2)) = N3.frac (27395273192422097586299394499406805662451564846373915956879141642094881) (122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27395273192422097586299394499406805662451564846373915956879141642094881 : Int) * 122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625 = (27395273192422097586299394499406805662451564846373915956879141642094881 : Int) * 122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F02LogP3 * (q11EdgeS005G024082F02LogY ^ 2)) = q11EdgeS005G024082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 3 q11EdgeS005G024082F02LogP3 q11EdgeS005G024082F02LogP4 q11EdgeS005G024082F02LogP3_exact hBridge19
theorem q11EdgeS005G024082F02LogP5_exact : (q11EdgeS005G024082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082F02LogP5 := by
  have hBridge1 : q11EdgeS005G024082F02LogP5 = N3.frac (11145371385730064771851210978831718453236067722844194136010781754338975232192019459536649) (2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625) := by simp only [q11EdgeS005G024082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F02LogP4 = N3.frac (27395273192422097586299394499406805662451564846373915956879141642094881) (122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625) := by simp only [q11EdgeS005G024082F02LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge10 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge9.trans hBridge8
  have hInt11 : (122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27395273192422097586299394499406805662451564846373915956879141642094881 : Int) * (406835562742737129 : Int) * (2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625 : Int) = (11145371385730064771851210978831718453236067722844194136010781754338975232192019459536649 : Int) * 122664005982240002780096187984542175608088586505854836617595556444509234825563257125390625 * 18714545570039342754025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F02LogP4 * (q11EdgeS005G024082F02LogY ^ 2)) = N3.frac (11145371385730064771851210978831718453236067722844194136010781754338975232192019459536649) (2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11145371385730064771851210978831718453236067722844194136010781754338975232192019459536649 : Int) * 2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625 = (11145371385730064771851210978831718453236067722844194136010781754338975232192019459536649 : Int) * 2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F02LogP4 * (q11EdgeS005G024082F02LogY ^ 2)) = q11EdgeS005G024082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 4 q11EdgeS005G024082F02LogP4 q11EdgeS005G024082F02LogP5 q11EdgeS005G024082F02LogP4_exact hBridge19
theorem q11EdgeS005G024082F02LogP6_exact : (q11EdgeS005G024082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082F02LogP6 := by
  have hBridge1 : q11EdgeS005G024082F02LogP6 = N3.frac (4534333439690290826428389076582380737938816668786255659475915299985126480356234485495937765600120348540721) (42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625) := by simp only [q11EdgeS005G024082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082F02LogP5 = N3.frac (11145371385730064771851210978831718453236067722844194136010781754338975232192019459536649) (2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625) := by simp only [q11EdgeS005G024082F02LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge10 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge9.trans hBridge8
  have hInt11 : (2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11145371385730064771851210978831718453236067722844194136010781754338975232192019459536649 : Int) * (406835562742737129 : Int) * (42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625 : Int) = (4534333439690290826428389076582380737938816668786255659475915299985126480356234485495937765600120348540721 : Int) * 2295601129758209082520117195967893641494232316077894795744206485969677876392963906778333154620443321941416015625 * 18714545570039342754025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082F02LogP5 * (q11EdgeS005G024082F02LogY ^ 2)) = N3.frac (4534333439690290826428389076582380737938816668786255659475915299985126480356234485495937765600120348540721) (42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4534333439690290826428389076582380737938816668786255659475915299985126480356234485495937765600120348540721 : Int) * 42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625 = (4534333439690290826428389076582380737938816668786255659475915299985126480356234485495937765600120348540721 : Int) * 42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082F02LogP5 * (q11EdgeS005G024082F02LogY ^ 2)) = q11EdgeS005G024082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02LogY ^ 2) 5 q11EdgeS005G024082F02LogP5 q11EdgeS005G024082F02LogP6 q11EdgeS005G024082F02LogP5_exact hBridge19
def q11EdgeS005G024082F02LogPositive : QI := ⟨((2276117111309 : Rat) / 1099511627776), ((2276117111311 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082F02LogPositive_exact : logPos q11EdgeS005G024082F02LogArgument q11EdgeS005G024082F02LogK = q11EdgeS005G024082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082F02LogArgument q11EdgeS005G024082F02LogK q11EdgeS005G024082F02LogDown q11EdgeS005G024082F02LogUp q11EdgeS005G024082F02LogY q11EdgeS005G024082F02LogH0 q11EdgeS005G024082F02LogP6 q11EdgeS005G024082F02LogPositive
    q11EdgeS005G024082F02LogDown_exact q11EdgeS005G024082F02LogUp_exact q11EdgeS005G024082F02LogY_exact q11EdgeS005G024082F02LogH0_exact q11EdgeS005G024082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F02LogDown = N3.frac (68081640109) (68719476736) := by simp only [q11EdgeS005G024082F02LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082F02LogUp = N3.frac (1089306241745) (1099511627776) := by simp only [q11EdgeS005G024082F02LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082F02LogY = N3.frac (-637836627) (136801116845) := by simp only [q11EdgeS005G024082F02LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082F02LogH0 = N3.frac (176762567879473431869851811077474836684590908582753377892233785656135157586503501333378606824971762513068996095868) (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125) := by simp only [q11EdgeS005G024082F02LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082F02LogP6 = N3.frac (4534333439690290826428389076582380737938816668786255659475915299985126480356234485495937765600120348540721) (42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625) := by simp only [q11EdgeS005G024082F02LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (68081640109 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (136801116845 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-637836627 : Int) * 1 < (0 : Int) * 136801116845 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G024082F02LogY) = N3.frac (637836627) (136801116845) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-637836627) (136801116845))
  have hInt18 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-637836627 : Int) * (176762567879473431869851811077474836684590908582753377892233785656135157586503501333378606824971762513068996095868 : Int) * (24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625 : Int) = (-112745640076101876319980582167497785508275328005288764927638767338350230771088854014172213091199168371580971888064613757236 : Int) * 136801116845 * 176761286991382099354049024089527810395055888337997899272303899419665196482258220821931652905774135789489033203125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0) = N3.frac (-112745640076101876319980582167497785508275328005288764927638767338350230771088854014172213091199168371580971888064613757236) (24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-112745640076101876319980582167497785508275328005288764927638767338350230771088854014172213091199168371580971888064613757236 : Int) * (24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625 : Int) = (-225491280152203752639961164334995571016550656010577529855277534676700461542177708028344426182398336743161943776129227514472 : Int) * 1 * 24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0)) = N3.frac (-225491280152203752639961164334995571016550656010577529855277534676700461542177708028344426182398336743161943776129227514472) (24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5877130832163368744438903754780130217411633531941584698009941835247265070271657676942119230213648752918519453476312209227201948304167003173828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (637836627 : Int) * (4534333439690290826428389076582380737938816668786255659475915299985126480356234485495937765600120348540721 : Int) * (5877130832163368744438903754780130217411633531941584698009941835247265070271657676942119230213648752918519453476312209227201948304167003173828125 : Int) = (2892163946865363025378126145650950417516665756390001493799778402680206224398802362649809366612297393907277854788067 : Int) * 136801116845 * 42961131953493802226998213033339875708612191132741074940088453012857894188573264911067760444011225593576545288593489547012929931640625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) = N3.frac (2892163946865363025378126145650950417516665756390001493799778402680206224398802362649809366612297393907277854788067) (5877130832163368744438903754780130217411633531941584698009941835247265070271657676942119230213648752918519453476312209227201948304167003173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (136801116845 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-637836627 : Int) * (-637836627 : Int) * (18714545570039342754025 : Int) = (406835562742737129 : Int) * 136801116845 * 136801116845 := by decide +kernel
  have hBridge37 : (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) = N3.frac (406835562742737129) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G024082F02LogY ^ 2) = (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogY) := pow_two q11EdgeS005G024082F02LogY
  have hBridge39 : (q11EdgeS005G024082F02LogY ^ 2) = N3.frac (406835562742737129) (18714545570039342754025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 18714545570039342754025 - (406835562742737129 : Int) * 1) * (18714545570039342754025 : Int) = (18714138734476600016896 : Int) * 1 * 18714545570039342754025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2)) = N3.frac (18714138734476600016896) (18714545570039342754025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5877130832163368744438903754780130217411633531941584698009941835247265070271657676942119230213648752918519453476312209227201948304167003173828125 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (18714545570039342754025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5877003069198435001271711662272051037393975419308472359830916010598760375681163990606580045941234536100103272216709220431158332673228800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (18714138734476600016896 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2892163946865363025378126145650950417516665756390001493799778402680206224398802362649809366612297393907277854788067 : Int) * 18714545570039342754025 * (5877003069198435001271711662272051037393975419308472359830916010598760375681163990606580045941234536100103272216709220431158332673228800000000000 : Int) = (2892163946865363025378126145650950417516665756390001493799778402680206224398802362649809366612297393907277854788067 : Int) * 5877130832163368744438903754780130217411633531941584698009941835247265070271657676942119230213648752918519453476312209227201948304167003173828125 * (18714138734476600016896 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2))) = N3.frac (2892163946865363025378126145650950417516665756390001493799778402680206224398802362649809366612297393907277854788067) (5877003069198435001271711662272051037393975419308472359830916010598760375681163990606580045941234536100103272216709220431158332673228800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (5877003069198435001271711662272051037393975419308472359830916010598760375681163990606580045941234536100103272216709220431158332673228800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2938501534599217500635855831136025518696987709654236179915458005299380187840581995303290022970617268050051636108354610215579166336614400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2892163946865363025378126145650950417516665756390001493799778402680206224398802362649809366612297393907277854788067 : Int) * (2938501534599217500635855831136025518696987709654236179915458005299380187840581995303290022970617268050051636108354610215579166336614400000000000 : Int) = (2892163946865363025378126145650950417516665756390001493799778402680206224398802362649809366612297393907277854788067 : Int) * 1 * 5877003069198435001271711662272051037393975419308472359830916010598760375681163990606580045941234536100103272216709220431158332673228800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2)))) = N3.frac (2892163946865363025378126145650950417516665756390001493799778402680206224398802362649809366612297393907277854788067) (2938501534599217500635855831136025518696987709654236179915458005299380187840581995303290022970617268050051636108354610215579166336614400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS005G024082F02LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G024082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G024082F02LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G024082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((1089306241745 : Int) * 68719476736 - (68081640109 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G024082F02LogUp - q11EdgeS005G024082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1089306241744 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (68081640109 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (1089306241744 : Int) = (1 : Int) * 1099511627776 * (68081640109 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082F02LogUp - q11EdgeS005G024082F02LogDown) / q11EdgeS005G024082F02LogDown) = N3.frac (1) (1089306241744) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (2938501534599217500635855831136025518696987709654236179915458005299380187840581995303290022970617268050051636108354610215579166336614400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (923529053731182643056983261214179448733338994462759942259143944522662344749897198523891150076479712815730514205482877496324880848650240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-225491280152203752639961164334995571016550656010577529855277534676700461542177708028344426182398336743161943776129227514472 : Int) * 2938501534599217500635855831136025518696987709654236179915458005299380187840581995303290022970617268050051636108354610215579166336614400000000000 - (2892163946865363025378126145650950417516665756390001493799778402680206224398802362649809366612297393907277854788067 : Int) * 24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625) * (923529053731182643056983261214179448733338994462759942259143944522662344749897198523891150076479712815730514205482877496324880848650240000000000 : Int) = (-8611990000373613899326720326821455735966095947713190820724935153050159221648755339669963191405550468541298729741334946311306512847031781473227 : Int) * 24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625 * 2938501534599217500635855831136025518696987709654236179915458005299380187840581995303290022970617268050051636108354610215579166336614400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2))))) = N3.frac (-8611990000373613899326720326821455735966095947713190820724935153050159221648755339669963191405550468541298729741334946311306512847031781473227) (923529053731182643056983261214179448733338994462759942259143944522662344749897198523891150076479712815730514205482877496324880848650240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G024082F02LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (923529053731182643056983261214179448733338994462759942259143944522662344749897198523891150076479712815730514205482877496324880848650240000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (45094192076717902493016760801473605895182568089001950305622262916145622302241074146674372562328110977330591513939593627750238322688000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8611990000373613899326720326821455735966095947713190820724935153050159221648755339669963191405550468541298729741334946311306512847031781473227 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 923529053731182643056983261214179448733338994462759942259143944522662344749897198523891150076479712815730514205482877496324880848650240000000000) * (45094192076717902493016760801473605895182568089001950305622262916145622302241074146674372562328110977330591513939593627750238322688000000000000000000000 : Int) = (93350228968579924445392856950696347844918443927062294535886021708159063568600612158170103204844026289890934862054805933755406217388288831394322341349313 : Int) * 923529053731182643056983261214179448733338994462759942259143944522662344749897198523891150076479712815730514205482877496324880848650240000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2))))) + ((q11EdgeS005G024082F02LogK : Rat) * L2.lo)) = N3.frac (93350228968579924445392856950696347844918443927062294535886021708159063568600612158170103204844026289890934862054805933755406217388288831394322341349313) (45094192076717902493016760801473605895182568089001950305622262916145622302241074146674372562328110977330591513939593627750238322688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2938501534599217500635855831136025518696987709654236179915458005299380187840581995303290022970617268050051636108354610215579166336614400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-225491280152203752639961164334995571016550656010577529855277534676700461542177708028344426182398336743161943776129227514472 : Int) * 2938501534599217500635855831136025518696987709654236179915458005299380187840581995303290022970617268050051636108354610215579166336614400000000000 + (2892163946865363025378126145650950417516665756390001493799778402680206224398802362649809366612297393907277854788067 : Int) * 24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625) * (32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000 : Int) = (-301419650013076486476435211375123343927775371611642903521051821171388926117126404024853586840229729462171803562650917055425185283685999546225471 : Int) * 24181141475380641081774659568329713730731046190831723471714986216858746234749289836122883987766791325316785554066787744140625 * 2938501534599217500635855831136025518696987709654236179915458005299380187840581995303290022970617268050051636108354610215579166336614400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2))))) = N3.frac (-301419650013076486476435211375123343927775371611642903521051821171388926117126404024853586840229729462171803562650917055425185283685999546225471) (32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1089306241744 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-301419650013076486476435211375123343927775371611642903521051821171388926117126404024853586840229729462171803562650917055425185283685999546225471 : Int) * 1089306241744 + (1 : Int) * 32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000) * (32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000 : Int) = (-301419649983402997385946913490055851217058343663490905360626784785579941307269524330621775810123161986554537043481748256978872952012399546225471 : Int) * 32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000 * 1089306241744 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2))))) + ((q11EdgeS005G024082F02LogUp - q11EdgeS005G024082F02LogDown) / q11EdgeS005G024082F02LogDown)) = N3.frac (-301419649983402997385946913490055851217058343663490905360626784785579941307269524330621775810123161986554537043481748256978872952012399546225471) (32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G024082F02LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (315659344537025317451117325610315241266277976623013652139355840413019356115687519026720607936296776841314140597577155394251668258816000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-301419649983402997385946913490055851217058343663490905360626784785579941307269524330621775810123161986554537043481748256978872952012399546225471 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000) * (315659344537025317451117325610315241266277976623013652139355840413019356115687519026720607936296776841314140597577155394251668258816000000000000000000000 : Int) = (653451602780349251285596276473140736448244910779806761121141083011700997962505525602627309173046956590343960921644338261967223980597020012557635163752889 : Int) * 32323516880591392506994414142496280705666864806196597979070038058293182066246401948336190252676789948550567997191900712371370829702758400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2))))) + ((q11EdgeS005G024082F02LogUp - q11EdgeS005G024082F02LogDown) / q11EdgeS005G024082F02LogDown)) + ((q11EdgeS005G024082F02LogK : Rat) * L2.hi)) = N3.frac (653451602780349251285596276473140736448244910779806761121141083011700997962505525602627309173046956590343960921644338261967223980597020012557635163752889) (315659344537025317451117325610315241266277976623013652139355840413019356115687519026720607936296776841314140597577155394251668258816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (45094192076717902493016760801473605895182568089001950305622262916145622302241074146674372562328110977330591513939593627750238322688000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2276117111309 : Int) * 45094192076717902493016760801473605895182568089001950305622262916145622302241074146674372562328110977330591513939593627750238322688000000000000000000000 ≤ (93350228968579924445392856950696347844918443927062294535886021708159063568600612158170103204844026289890934862054805933755406217388288831394322341349313 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (93350228968579924445392856950696347844918443927062294535886021708159063568600612158170103204844026289890934862054805933755406217388288831394322341349313 : Int) * 1099511627776 < ((2276117111309 : Int)+1) * 45094192076717902493016760801473605895182568089001950305622262916145622302241074146674372562328110977330591513939593627750238322688000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2))))) + ((q11EdgeS005G024082F02LogK : Rat) * L2.lo))) = N3.frac (2276117111309) 1099511627776 := root129_rdn_cert (2276117111309 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (315659344537025317451117325610315241266277976623013652139355840413019356115687519026720607936296776841314140597577155394251668258816000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2276117111311 : Int)-1) * 315659344537025317451117325610315241266277976623013652139355840413019356115687519026720607936296776841314140597577155394251668258816000000000000000000000 < (653451602780349251285596276473140736448244910779806761121141083011700997962505525602627309173046956590343960921644338261967223980597020012557635163752889 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (653451602780349251285596276473140736448244910779806761121141083011700997962505525602627309173046956590343960921644338261967223980597020012557635163752889 : Int) * 1099511627776 ≤ (2276117111311 : Int) * 315659344537025317451117325610315241266277976623013652139355840413019356115687519026720607936296776841314140597577155394251668258816000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2))))) + ((q11EdgeS005G024082F02LogUp - q11EdgeS005G024082F02LogDown) / q11EdgeS005G024082F02LogDown)) + ((q11EdgeS005G024082F02LogK : Rat) * L2.hi))) = N3.frac (2276117111311) 1099511627776 := root129_rup_cert (2276117111311 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G024082F02LogPositive.lo = N3.frac (2276117111309) (1099511627776) := by simp only [q11EdgeS005G024082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G024082F02LogPositive.hi = N3.frac (2276117111311) (1099511627776) := by simp only [q11EdgeS005G024082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2276117111309 : Int) * 1099511627776 = (2276117111309 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2))))) + ((q11EdgeS005G024082F02LogK : Rat) * L2.lo))) = q11EdgeS005G024082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2276117111311 : Int) * 1099511627776 = (2276117111311 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G024082F02LogY * q11EdgeS005G024082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082F02LogY) * q11EdgeS005G024082F02LogP6) / ((1 : Rat) - (q11EdgeS005G024082F02LogY ^ 2))))) + ((q11EdgeS005G024082F02LogUp - q11EdgeS005G024082F02LogDown) / q11EdgeS005G024082F02LogDown)) + ((q11EdgeS005G024082F02LogK : Rat) * L2.hi))) = q11EdgeS005G024082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G024082F02LogValue : QI := ⟨((2276117111309 : Rat) / 1099511627776), ((2276117111311 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082F02LogValue_exact : logI q11EdgeS005G024082F02LogArgument = q11EdgeS005G024082F02LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082F02LogArgument q11EdgeS005G024082F02LogK q11EdgeS005G024082F02LogPositive q11EdgeS005G024082F02LogValue q11EdgeS005G024082F02LogK_exact q11EdgeS005G024082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F02LogArgument = N3.frac (10423172420983709443099709859182704065500853161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082F02LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (10423172420983709443099709859182704065500853161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F02LogPositive.lo = N3.frac (2276117111309) (1099511627776) := by simp only [q11EdgeS005G024082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082F02LogPositive.hi = N3.frac (2276117111311) (1099511627776) := by simp only [q11EdgeS005G024082F02LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082F02LogValue.lo = N3.frac (2276117111309) (1099511627776) := by simp only [q11EdgeS005G024082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082F02LogValue.hi = N3.frac (2276117111311) (1099511627776) := by simp only [q11EdgeS005G024082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2276117111309 : Int) * 1099511627776 = (2276117111309 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082F02LogPositive.lo = q11EdgeS005G024082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2276117111311 : Int) * 1099511627776 = (2276117111311 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082F02LogPositive.hi = q11EdgeS005G024082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082F02AtanMagnitude : Rat := ((97996967096338487721869 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082F02AtanReduced : Rat := ((28631571051950000000000 : Rat) / 97996967096338487721869)
def q11EdgeS005G024082F02AtanRatio : Rat := ((16529317111461512278131 : Rat) / 420619439437303950887476)
def q11EdgeS005G024082F02AtanDown : Rat := ((43208122733 : Rat) / 1099511627776)
def q11EdgeS005G024082F02AtanUp : Rat := ((21604061367 : Rat) / 549755813888)
def q11EdgeS005G024082F02AtanIndex : Nat := 1
theorem q11EdgeS005G024082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082F02AtanArgument = q11EdgeS005G024082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082F02AtanArgument = N3.frac (97996967096338487721869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 28631571051950000000000 ≤ (97996967096338487721869 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G024082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082F02AtanMagnitude = N3.frac (97996967096338487721869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (97996967096338487721869 : Int) * 28631571051950000000000 = (97996967096338487721869 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082F02AtanArgument = q11EdgeS005G024082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082F02AtanMagnitude = q11EdgeS005G024082F02AtanReduced := by
  have hBridge1 : q11EdgeS005G024082F02AtanMagnitude = N3.frac (97996967096338487721869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 28631571051950000000000 < (97996967096338487721869 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (97996967096338487721869 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (97996967096338487721869 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 28631571051950000000000 * (97996967096338487721869 : Int) = (28631571051950000000000 : Int) * 1 * (97996967096338487721869 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G024082F02AtanMagnitude) = N3.frac (28631571051950000000000) (97996967096338487721869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G024082F02AtanReduced = N3.frac (28631571051950000000000) (97996967096338487721869) := by simp only [q11EdgeS005G024082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (97996967096338487721869 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (97996967096338487721869 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (28631571051950000000000 : Int) * 97996967096338487721869 = (28631571051950000000000 : Int) * 97996967096338487721869 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G024082F02AtanMagnitude) = q11EdgeS005G024082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G024082F02AtanIndex_exact : atIdx q11EdgeS005G024082F02AtanReduced = q11EdgeS005G024082F02AtanIndex := by
  have hBridge1 : q11EdgeS005G024082F02AtanReduced = N3.frac (28631571051950000000000) (97996967096338487721869) := by simp only [q11EdgeS005G024082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (97996967096338487721869 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 97996967096338487721869 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (97996967096338487721869 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (28631571051950000000000 : Int) * 8 < (3 : Int) * 97996967096338487721869 := by decide +kernel
  have hBridge25 : q11EdgeS005G024082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G024082F02AtanIndex]
theorem q11EdgeS005G024082F02AtanRatio_exact : (q11EdgeS005G024082F02AtanReduced - (q11EdgeS005G024082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082F02AtanReduced * ((q11EdgeS005G024082F02AtanIndex : Rat) / 4)) = q11EdgeS005G024082F02AtanRatio := by
  have hBridge1 : q11EdgeS005G024082F02AtanReduced = N3.frac (28631571051950000000000) (97996967096338487721869) := by simp only [q11EdgeS005G024082F02AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G024082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G024082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G024082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (97996967096338487721869 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (391987868385353950887476 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((28631571051950000000000 : Int) * 4 - (1 : Int) * 97996967096338487721869) * (391987868385353950887476 : Int) = (16529317111461512278131 : Int) * 97996967096338487721869 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082F02AtanReduced - ((q11EdgeS005G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (16529317111461512278131) (391987868385353950887476) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (97996967096338487721869 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (97996967096338487721869 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28631571051950000000000 : Int) * (1 : Int) * (97996967096338487721869 : Int) = (7157892762987500000000 : Int) * 97996967096338487721869 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082F02AtanReduced * ((q11EdgeS005G024082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (7157892762987500000000) (97996967096338487721869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (97996967096338487721869 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (97996967096338487721869 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 97996967096338487721869 + (7157892762987500000000 : Int) * 1) * (97996967096338487721869 : Int) = (105154859859325987721869 : Int) * 1 * 97996967096338487721869 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082F02AtanReduced * ((q11EdgeS005G024082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (105154859859325987721869) (97996967096338487721869) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (391987868385353950887476 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (97996967096338487721869 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (420619439437303950887476 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (105154859859325987721869 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (16529317111461512278131 : Int) * 97996967096338487721869 * (420619439437303950887476 : Int) = (16529317111461512278131 : Int) * 391987868385353950887476 * (105154859859325987721869 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082F02AtanReduced - ((q11EdgeS005G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082F02AtanReduced * ((q11EdgeS005G024082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (16529317111461512278131) (420619439437303950887476) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082F02AtanRatio = N3.frac (16529317111461512278131) (420619439437303950887476) := by simp only [q11EdgeS005G024082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (420619439437303950887476 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (420619439437303950887476 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (16529317111461512278131 : Int) * 420619439437303950887476 = (16529317111461512278131 : Int) * 420619439437303950887476 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082F02AtanReduced - ((q11EdgeS005G024082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082F02AtanReduced * ((q11EdgeS005G024082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082F02AtanDown_exact : rdn q11EdgeS005G024082F02AtanRatio = q11EdgeS005G024082F02AtanDown := by
  have hBridge1 : q11EdgeS005G024082F02AtanRatio = N3.frac (16529317111461512278131) (420619439437303950887476) := by simp only [q11EdgeS005G024082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (420619439437303950887476 : Nat) := by decide +kernel
  have hInt3 : (43208122733 : Int) * 420619439437303950887476 ≤ (16529317111461512278131 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16529317111461512278131 : Int) * 1099511627776 < ((43208122733 : Int)+1) * 420619439437303950887476 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082F02AtanRatio) = N3.frac (43208122733) 1099511627776 := root129_rdn_cert (43208122733 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (43208122733 : Int) * 1099511627776 = (43208122733 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082F02AtanRatio) = q11EdgeS005G024082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082F02AtanUp_exact : rup q11EdgeS005G024082F02AtanRatio = q11EdgeS005G024082F02AtanUp := by
  have hBridge1 : q11EdgeS005G024082F02AtanRatio = N3.frac (16529317111461512278131) (420619439437303950887476) := by simp only [q11EdgeS005G024082F02AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (420619439437303950887476 : Nat) := by decide +kernel
  have hInt3 : ((43208122734 : Int)-1) * 420619439437303950887476 < (16529317111461512278131 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (16529317111461512278131 : Int) * 1099511627776 ≤ (43208122734 : Int) * 420619439437303950887476 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082F02AtanRatio) = N3.frac (43208122734) 1099511627776 := root129_rup_cert (43208122734 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082F02AtanUp = N3.frac (21604061367) (549755813888) := by simp only [q11EdgeS005G024082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (43208122734 : Int) * 549755813888 = (21604061367 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082F02AtanRatio) = q11EdgeS005G024082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082F02AtanH0 : Rat := ((8942894223574021976669803601142138778300738076109241613574624579716097369127363109845293183561999164999300340728582056176493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G024082F02AtanH1 : Rat := ((2464781614676187927513839124666302255354316838171851079453310996814677021433453504995672721402279323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G024082F02AtanH2 : Rat := ((1223076009500333196191029851707691271275567105915607126204231298207292166813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G024082F02AtanH3 : Rat := ((144515093124743849776663626495804335850232130799919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G024082F02AtanH4 : Rat := ((13281381538929930999264335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082F02AtanP1 : Rat := ((1866941870109991389289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082F02AtanP2 : Rat := ((3485471946369791960018305366577724343925521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082F02AtanP3 : Rat := ((6507173513771531015056588573133967936134163644452714102733144569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082F02AtanP4 : Rat := ((12148514688930825921137060097029988413318243359273141876681418494855545673171995121441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082F02AtanP5 : Rat := ((22680570732411216454285420716935626405096107730552927673602368075278391752042514171612318113525225861645449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082F02AtanP6 : Rat := ((42343307138329733540863734825665889012745116855275932523779884077854400664111038971300157031027767296725175046919525035054195761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082F02AtanH6_exact : hsum (-q11EdgeS005G024082F02AtanDown ^ 2) 6 0 = q11EdgeS005G024082F02AtanH6 := by
  have hBridge1 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge8 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (-1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082F02AtanH5_exact : hsum (-q11EdgeS005G024082F02AtanDown ^ 2) 5 1 = q11EdgeS005G024082F02AtanH5 := by
  have hBridge1 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge8 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (-1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F02AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082F02AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1866941870109991389289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH6)) = q11EdgeS005G024082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F02AtanDown ^ 2) 5 0 q11EdgeS005G024082F02AtanH6 q11EdgeS005G024082F02AtanH5 q11EdgeS005G024082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6b438e171b2bc092 : q11EdgeS005G024082F02AtanH4 = N3.frac (13281381538929930999264335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanH4_exact : hsum (-q11EdgeS005G024082F02AtanDown ^ 2) 4 2 = q11EdgeS005G024082F02AtanH4 := by
  have hBridge1 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge8 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (-1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F02AtanH4 = N3.frac (13281381538929930999264335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b438e171b2bc092
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F02AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082F02AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1866941870109991389289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1866941870109991389289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH5) = N3.frac (-1866941870109991389289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1866941870109991389289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281381538929930999264335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH5)) = N3.frac (13281381538929930999264335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281381538929930999264335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281381538929930999264335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH5)) = q11EdgeS005G024082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F02AtanDown ^ 2) 4 1 q11EdgeS005G024082F02AtanH5 q11EdgeS005G024082F02AtanH4 q11EdgeS005G024082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4675ca79a4e1538 : q11EdgeS005G024082F02AtanH3 = N3.frac (144515093124743849776663626495804335850232130799919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanH3_exact : hsum (-q11EdgeS005G024082F02AtanDown ^ 2) 3 3 = q11EdgeS005G024082F02AtanH3 := by
  have hBridge1 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge8 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (-1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F02AtanH3 = N3.frac (144515093124743849776663626495804335850232130799919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4675ca79a4e1538
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F02AtanH4 = N3.frac (13281381538929930999264335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6b438e171b2bc092
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1866941870109991389289 : Int) * (13281381538929930999264335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24795567287934160785881706158240442243598707815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH4) = N3.frac (-24795567287934160785881706158240442243598707815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24795567287934160785881706158240442243598707815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144515093124743849776663626495804335850232130799919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH4)) = N3.frac (144515093124743849776663626495804335850232130799919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144515093124743849776663626495804335850232130799919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144515093124743849776663626495804335850232130799919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH4)) = q11EdgeS005G024082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F02AtanDown ^ 2) 3 2 q11EdgeS005G024082F02AtanH4 q11EdgeS005G024082F02AtanH3 q11EdgeS005G024082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cd30a0c0db8bd318 : q11EdgeS005G024082F02AtanH2 = N3.frac (1223076009500333196191029851707691271275567105915607126204231298207292166813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanH2_exact : hsum (-q11EdgeS005G024082F02AtanDown ^ 2) 2 4 = q11EdgeS005G024082F02AtanH2 := by
  have hBridge1 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge8 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (-1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F02AtanH2 = N3.frac (1223076009500333196191029851707691271275567105915607126204231298207292166813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd30a0c0db8bd318
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F02AtanH3 = N3.frac (144515093124743849776663626495804335850232130799919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4675ca79a4e1538
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1866941870109991389289 : Int) * (144515093124743849776663626495804335850232130799919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-269801278217428842039063261430252038575846923839362354808359857698667591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH3) = N3.frac (-269801278217428842039063261430252038575846923839362354808359857698667591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-269801278217428842039063261430252038575846923839362354808359857698667591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223076009500333196191029851707691271275567105915607126204231298207292166813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH3)) = N3.frac (1223076009500333196191029851707691271275567105915607126204231298207292166813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223076009500333196191029851707691271275567105915607126204231298207292166813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223076009500333196191029851707691271275567105915607126204231298207292166813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH3)) = q11EdgeS005G024082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F02AtanDown ^ 2) 2 3 q11EdgeS005G024082F02AtanH3 q11EdgeS005G024082F02AtanH2 q11EdgeS005G024082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e1775c334e078edf : q11EdgeS005G024082F02AtanH1 = N3.frac (2464781614676187927513839124666302255354316838171851079453310996814677021433453504995672721402279323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanH1_exact : hsum (-q11EdgeS005G024082F02AtanDown ^ 2) 1 5 = q11EdgeS005G024082F02AtanH1 := by
  have hBridge1 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge8 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (-1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F02AtanH1 = N3.frac (2464781614676187927513839124666302255354316838171851079453310996814677021433453504995672721402279323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1775c334e078edf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F02AtanH2 = N3.frac (1223076009500333196191029851707691271275567105915607126204231298207292166813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cd30a0c0db8bd318
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1866941870109991389289 : Int) * (1223076009500333196191029851707691271275567105915607126204231298207292166813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2283411812463217652410945959530437011806885150082869835522060219986761843186330280848489009465957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH2) = N3.frac (-2283411812463217652410945959530437011806885150082869835522060219986761843186330280848489009465957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2283411812463217652410945959530437011806885150082869835522060219986761843186330280848489009465957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464781614676187927513839124666302255354316838171851079453310996814677021433453504995672721402279323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH2)) = N3.frac (2464781614676187927513839124666302255354316838171851079453310996814677021433453504995672721402279323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464781614676187927513839124666302255354316838171851079453310996814677021433453504995672721402279323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464781614676187927513839124666302255354316838171851079453310996814677021433453504995672721402279323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH2)) = q11EdgeS005G024082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F02AtanDown ^ 2) 1 4 q11EdgeS005G024082F02AtanH2 q11EdgeS005G024082F02AtanH1 q11EdgeS005G024082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f42692476ec8b479 : q11EdgeS005G024082F02AtanH0 = N3.frac (8942894223574021976669803601142138778300738076109241613574624579716097369127363109845293183561999164999300340728582056176493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanH0_exact : hsum (-q11EdgeS005G024082F02AtanDown ^ 2) 0 6 = q11EdgeS005G024082F02AtanH0 := by
  have hBridge1 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge8 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (-1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082F02AtanH0 = N3.frac (8942894223574021976669803601142138778300738076109241613574624579716097369127363109845293183561999164999300340728582056176493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f42692476ec8b479
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082F02AtanH1 = N3.frac (2464781614676187927513839124666302255354316838171851079453310996814677021433453504995672721402279323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e1775c334e078edf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1866941870109991389289 : Int) * (2464781614676187927513839124666302255354316838171851079453310996814677021433453504995672721402279323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4601603997116286487956329848297366251692496044017858383610090697246641160991629546427965553678420926104150156988008371347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH1) = N3.frac (-4601603997116286487956329848297366251692496044017858383610090697246641160991629546427965553678420926104150156988008371347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4601603997116286487956329848297366251692496044017858383610090697246641160991629546427965553678420926104150156988008371347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942894223574021976669803601142138778300738076109241613574624579716097369127363109845293183561999164999300340728582056176493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH1)) = N3.frac (8942894223574021976669803601142138778300738076109241613574624579716097369127363109845293183561999164999300340728582056176493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942894223574021976669803601142138778300738076109241613574624579716097369127363109845293183561999164999300340728582056176493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942894223574021976669803601142138778300738076109241613574624579716097369127363109845293183561999164999300340728582056176493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082F02AtanDown ^ 2)) * q11EdgeS005G024082F02AtanH1)) = q11EdgeS005G024082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082F02AtanDown ^ 2) 0 5 q11EdgeS005G024082F02AtanH1 q11EdgeS005G024082F02AtanH0 q11EdgeS005G024082F02AtanH1_exact hBridge33
theorem q11EdgeS005G024082F02AtanP0_exact : (q11EdgeS005G024082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082F02AtanP0 := by
  have hBridge1 : q11EdgeS005G024082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4c0e3e2d36756e0f : q11EdgeS005G024082F02AtanP1 = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanP1_exact : (q11EdgeS005G024082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082F02AtanP1 := by
  have hBridge1 : q11EdgeS005G024082F02AtanP1 = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c0e3e2d36756e0f
  have hBridge2 : q11EdgeS005G024082F02AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082F02AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge10 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1866941870109991389289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F02AtanP0 * (q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1866941870109991389289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1866941870109991389289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F02AtanP0 * (q11EdgeS005G024082F02AtanDown ^ 2)) = q11EdgeS005G024082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02AtanDown ^ 2) 0 q11EdgeS005G024082F02AtanP0 q11EdgeS005G024082F02AtanP1 q11EdgeS005G024082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3f71a788daa70f6c : q11EdgeS005G024082F02AtanP2 = N3.frac (3485471946369791960018305366577724343925521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanP2_exact : (q11EdgeS005G024082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082F02AtanP2 := by
  have hBridge1 : q11EdgeS005G024082F02AtanP2 = N3.frac (3485471946369791960018305366577724343925521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f71a788daa70f6c
  have hBridge2 : q11EdgeS005G024082F02AtanP1 = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c0e3e2d36756e0f
  have hBridge3 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge10 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1866941870109991389289 : Int) * (1866941870109991389289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3485471946369791960018305366577724343925521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F02AtanP1 * (q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (3485471946369791960018305366577724343925521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3485471946369791960018305366577724343925521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3485471946369791960018305366577724343925521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F02AtanP1 * (q11EdgeS005G024082F02AtanDown ^ 2)) = q11EdgeS005G024082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02AtanDown ^ 2) 1 q11EdgeS005G024082F02AtanP1 q11EdgeS005G024082F02AtanP2 q11EdgeS005G024082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9612b9b3aaa3f2ad : q11EdgeS005G024082F02AtanP3 = N3.frac (6507173513771531015056588573133967936134163644452714102733144569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanP3_exact : (q11EdgeS005G024082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082F02AtanP3 := by
  have hBridge1 : q11EdgeS005G024082F02AtanP3 = N3.frac (6507173513771531015056588573133967936134163644452714102733144569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9612b9b3aaa3f2ad
  have hBridge2 : q11EdgeS005G024082F02AtanP2 = N3.frac (3485471946369791960018305366577724343925521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f71a788daa70f6c
  have hBridge3 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge10 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3485471946369791960018305366577724343925521 : Int) * (1866941870109991389289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6507173513771531015056588573133967936134163644452714102733144569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F02AtanP2 * (q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (6507173513771531015056588573133967936134163644452714102733144569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6507173513771531015056588573133967936134163644452714102733144569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6507173513771531015056588573133967936134163644452714102733144569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F02AtanP2 * (q11EdgeS005G024082F02AtanDown ^ 2)) = q11EdgeS005G024082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02AtanDown ^ 2) 2 q11EdgeS005G024082F02AtanP2 q11EdgeS005G024082F02AtanP3 q11EdgeS005G024082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31e42b730f8a137a : q11EdgeS005G024082F02AtanP4 = N3.frac (12148514688930825921137060097029988413318243359273141876681418494855545673171995121441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanP4_exact : (q11EdgeS005G024082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082F02AtanP4 := by
  have hBridge1 : q11EdgeS005G024082F02AtanP4 = N3.frac (12148514688930825921137060097029988413318243359273141876681418494855545673171995121441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31e42b730f8a137a
  have hBridge2 : q11EdgeS005G024082F02AtanP3 = N3.frac (6507173513771531015056588573133967936134163644452714102733144569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9612b9b3aaa3f2ad
  have hBridge3 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge10 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6507173513771531015056588573133967936134163644452714102733144569 : Int) * (1866941870109991389289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12148514688930825921137060097029988413318243359273141876681418494855545673171995121441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F02AtanP3 * (q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (12148514688930825921137060097029988413318243359273141876681418494855545673171995121441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12148514688930825921137060097029988413318243359273141876681418494855545673171995121441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12148514688930825921137060097029988413318243359273141876681418494855545673171995121441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F02AtanP3 * (q11EdgeS005G024082F02AtanDown ^ 2)) = q11EdgeS005G024082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02AtanDown ^ 2) 3 q11EdgeS005G024082F02AtanP3 q11EdgeS005G024082F02AtanP4 q11EdgeS005G024082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3f410edc216c5718 : q11EdgeS005G024082F02AtanP5 = N3.frac (22680570732411216454285420716935626405096107730552927673602368075278391752042514171612318113525225861645449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanP5_exact : (q11EdgeS005G024082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082F02AtanP5 := by
  have hBridge1 : q11EdgeS005G024082F02AtanP5 = N3.frac (22680570732411216454285420716935626405096107730552927673602368075278391752042514171612318113525225861645449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f410edc216c5718
  have hBridge2 : q11EdgeS005G024082F02AtanP4 = N3.frac (12148514688930825921137060097029988413318243359273141876681418494855545673171995121441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31e42b730f8a137a
  have hBridge3 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge10 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12148514688930825921137060097029988413318243359273141876681418494855545673171995121441 : Int) * (1866941870109991389289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (22680570732411216454285420716935626405096107730552927673602368075278391752042514171612318113525225861645449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F02AtanP4 * (q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (22680570732411216454285420716935626405096107730552927673602368075278391752042514171612318113525225861645449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22680570732411216454285420716935626405096107730552927673602368075278391752042514171612318113525225861645449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (22680570732411216454285420716935626405096107730552927673602368075278391752042514171612318113525225861645449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F02AtanP4 * (q11EdgeS005G024082F02AtanDown ^ 2)) = q11EdgeS005G024082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02AtanDown ^ 2) 4 q11EdgeS005G024082F02AtanP4 q11EdgeS005G024082F02AtanP5 q11EdgeS005G024082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d454f67243be1a24 : q11EdgeS005G024082F02AtanP6 = N3.frac (42343307138329733540863734825665889012745116855275932523779884077854400664111038971300157031027767296725175046919525035054195761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanP6_exact : (q11EdgeS005G024082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082F02AtanP6 := by
  have hBridge1 : q11EdgeS005G024082F02AtanP6 = N3.frac (42343307138329733540863734825665889012745116855275932523779884077854400664111038971300157031027767296725175046919525035054195761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d454f67243be1a24
  have hBridge2 : q11EdgeS005G024082F02AtanP5 = N3.frac (22680570732411216454285420716935626405096107730552927673602368075278391752042514171612318113525225861645449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3f410edc216c5718
  have hBridge3 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43208122733 : Int) * (43208122733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1866941870109991389289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082F02AtanDown ^ 2) = (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanDown) := pow_two q11EdgeS005G024082F02AtanDown
  have hBridge10 : (q11EdgeS005G024082F02AtanDown ^ 2) = N3.frac (1866941870109991389289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22680570732411216454285420716935626405096107730552927673602368075278391752042514171612318113525225861645449 : Int) * (1866941870109991389289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (42343307138329733540863734825665889012745116855275932523779884077854400664111038971300157031027767296725175046919525035054195761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082F02AtanP5 * (q11EdgeS005G024082F02AtanDown ^ 2)) = N3.frac (42343307138329733540863734825665889012745116855275932523779884077854400664111038971300157031027767296725175046919525035054195761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42343307138329733540863734825665889012745116855275932523779884077854400664111038971300157031027767296725175046919525035054195761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (42343307138329733540863734825665889012745116855275932523779884077854400664111038971300157031027767296725175046919525035054195761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082F02AtanP5 * (q11EdgeS005G024082F02AtanDown ^ 2)) = q11EdgeS005G024082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082F02AtanDown ^ 2) 5 q11EdgeS005G024082F02AtanP5 q11EdgeS005G024082F02AtanP6 q11EdgeS005G024082F02AtanP5_exact hBridge19
def q11EdgeS005G024082F02AtanSeries : QI := ⟨((6072765305876261039380654500074710618470801752603741877942395064150600097559650581012393745881026980280195171779921685854209337069084817328486993211040977719227 : Rat) / (45045 * 2 ^ 520)), ((6072765306016880215508591815592972984402645520316824451314471857222333995910733620112777203648876876562427087202043253287477495716990819423567111015584418951237 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G024082F02AtanShifted : QI := ⟨((4191351476590213468465827928635618355364693232045100301064080279045981087229870022728980572239010951801102003168888139991137768454706074683057621603635689275637315912641565899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4191351476603623958162059973439127655648430747419064985630957501695239614081262448801997335016720656500627131956474045816010783953299906445882851034214939368386663323260660533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G024082F02AtanPositive : QI := ⟨((18970021501856872971810908654426270801281002066512861572256824824977377540103439203806608612683166694986049694041379048594218431506432188961220920944400004775098256408885351627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18970021501870283461580865639196120956832111646833625858729501368108640993675969059717570548890400682347933273483375130798522292348288992423351246035533958632891195582136167221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G024082F02AtanValue : QI := ⟨((1414566036267 : Rat) / 1099511627776), ((1414566036269 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c92832f85107aadf : q11EdgeS005G024082F02AtanSeries.lo = N3.frac (6072765305876261039380654500074710618470801752603741877942395064150600097559650581012393745881026980280195171779921685854209337069084817328486993211040977719227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb1b87a247998c69 : q11EdgeS005G024082F02AtanSeries.hi = N3.frac (6072765306016880215508591815592972984402645520316824451314471857222333995910733620112777203648876876562427087202043253287477495716990819423567111015584418951237) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanSeries_exact : atser q11EdgeS005G024082F02AtanRatio = q11EdgeS005G024082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082F02AtanRatio q11EdgeS005G024082F02AtanDown q11EdgeS005G024082F02AtanUp q11EdgeS005G024082F02AtanH0 q11EdgeS005G024082F02AtanP6 q11EdgeS005G024082F02AtanSeries
    q11EdgeS005G024082F02AtanDown_exact q11EdgeS005G024082F02AtanUp_exact q11EdgeS005G024082F02AtanH0_exact q11EdgeS005G024082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F02AtanDown = N3.frac (43208122733) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082F02AtanUp = N3.frac (21604061367) (549755813888) := by simp only [q11EdgeS005G024082F02AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082F02AtanH0 = N3.frac (8942894223574021976669803601142138778300738076109241613574624579716097369127363109845293183561999164999300340728582056176493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f42692476ec8b479
  have hBridge7 : q11EdgeS005G024082F02AtanP6 = N3.frac (42343307138329733540863734825665889012745116855275932523779884077854400664111038971300157031027767296725175046919525035054195761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d454f67243be1a24
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43208122733 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G024082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (43208122733 : Int) * (8942894223574021976669803601142138778300738076109241613574624579716097369127363109845293183561999164999300340728582056176493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (386405671200423083478388136613154911310936967977014406754883337694771677421033510358851988517715158036133286981329292124335410253515369 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanH0) = N3.frac (386405671200423083478388136613154911310936967977014406754883337694771677421033510358851988517715158036133286981329292124335410253515369) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43208122733 : Int) * (42343307138329733540863734825665889012745116855275932523779884077854400664111038971300157031027767296725175046919525035054195761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1829574811754066135456826925176138090914247210329189491068507672312445471199066480212083249578820658487864992398207871288687817747896334813 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanP6) = N3.frac (1829574811754066135456826925176138090914247210329189491068507672312445471199066480212083249578820658487864992398207871288687817747896334813) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1829574811754066135456826925176138090914247210329189491068507672312445471199066480212083249578820658487864992398207871288687817747896334813 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1829574811754066135456826925176138090914247210329189491068507672312445471199066480212083249578820658487864992398207871288687817747896334813 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanP6) / (13 : Rat)) = N3.frac (1829574811754066135456826925176138090914247210329189491068507672312445471199066480212083249578820658487864992398207871288687817747896334813) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((386405671200423083478388136613154911310936967977014406754883337694771677421033510358851988517715158036133286981329292124335410253515369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1829574811754066135456826925176138090914247210329189491068507672312445471199066480212083249578820658487864992398207871288687817747896334813 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6072765305876261039380654500074710618470801752603741877942395064150600097559650581012393745881026980280195171779921685854209337069084817328486993211040977719227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanH0) - ((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanP6) / (13 : Rat))) = N3.frac (6072765305876261039380654500074710618470801752603741877942395064150600097559650581012393745881026980280195171779921685854209337069084817328486993211040977719227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((386405671200423083478388136613154911310936967977014406754883337694771677421033510358851988517715158036133286981329292124335410253515369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1829574811754066135456826925176138090914247210329189491068507672312445471199066480212083249578820658487864992398207871288687817747896334813 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6072765305876261052059607945530388937186612344074378847978128231731883270664408750137640861290557688149932091361148849175113734388665365359093570203962577973317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanH0) + ((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanP6) / (13 : Rat))) = N3.frac (6072765305876261052059607945530388937186612344074378847978128231731883270664408750137640861290557688149932091361148849175113734388665365359093570203962577973317) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((21604061367 : Int) * 1099511627776 - (43208122733 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G024082F02AtanUp - q11EdgeS005G024082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6072765305876261052059607945530388937186612344074378847978128231731883270664408750137640861290557688149932091361148849175113734388665365359093570203962577973317 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6072765306016880215508591815592972984402645520316824451314471857222333995910733620112777203648876876562427087202043253287477495716990819423567111015584418951237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanH0) + ((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G024082F02AtanUp - q11EdgeS005G024082F02AtanDown)) = N3.frac (6072765306016880215508591815592972984402645520316824451314471857222333995910733620112777203648876876562427087202043253287477495716990819423567111015584418951237) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G024082F02AtanSeries.lo = N3.frac (6072765305876261039380654500074710618470801752603741877942395064150600097559650581012393745881026980280195171779921685854209337069084817328486993211040977719227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c92832f85107aadf
  have hBridge52 : q11EdgeS005G024082F02AtanSeries.hi = N3.frac (6072765306016880215508591815592972984402645520316824451314471857222333995910733620112777203648876876562427087202043253287477495716990819423567111015584418951237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb1b87a247998c69
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6072765305876261039380654500074710618470801752603741877942395064150600097559650581012393745881026980280195171779921685854209337069084817328486993211040977719227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6072765305876261039380654500074710618470801752603741877942395064150600097559650581012393745881026980280195171779921685854209337069084817328486993211040977719227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanH0) - ((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanP6) / (13 : Rat))) = q11EdgeS005G024082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6072765306016880215508591815592972984402645520316824451314471857222333995910733620112777203648876876562427087202043253287477495716990819423567111015584418951237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6072765306016880215508591815592972984402645520316824451314471857222333995910733620112777203648876876562427087202043253287477495716990819423567111015584418951237 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanH0) + ((q11EdgeS005G024082F02AtanDown * q11EdgeS005G024082F02AtanP6) / (13 : Rat))) + (q11EdgeS005G024082F02AtanUp - q11EdgeS005G024082F02AtanDown)) = q11EdgeS005G024082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_60970b14792d6474 : q11EdgeS005G024082F02AtanShifted.lo = N3.frac (4191351476590213468465827928635618355364693232045100301064080279045981087229870022728980572239010951801102003168888139991137768454706074683057621603635689275637315912641565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_088bd5d438229d4f : q11EdgeS005G024082F02AtanShifted.hi = N3.frac (4191351476603623958162059973439127655648430747419064985630957501695239614081262448801997335016720656500627131956474045816010783953299906445882851034214939368386663323260660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanShifted_exact : atanS q11EdgeS005G024082F02AtanReduced = q11EdgeS005G024082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082F02AtanReduced q11EdgeS005G024082F02AtanRatio q11EdgeS005G024082F02AtanIndex q11EdgeS005G024082F02AtanSeries q11EdgeS005G024082F02AtanShifted
    q11EdgeS005G024082F02AtanIndex_exact q11EdgeS005G024082F02AtanRatio_exact q11EdgeS005G024082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082F02AtanSeries.lo = N3.frac (6072765305876261039380654500074710618470801752603741877942395064150600097559650581012393745881026980280195171779921685854209337069084817328486993211040977719227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c92832f85107aadf
  have hBridge9 : q11EdgeS005G024082F02AtanSeries.hi = N3.frac (6072765306016880215508591815592972984402645520316824451314471857222333995910733620112777203648876876562427087202043253287477495716990819423567111015584418951237) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb1b87a247998c69
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6072765305876261039380654500074710618470801752603741877942395064150600097559650581012393745881026980280195171779921685854209337069084817328486993211040977719227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4191351476590213468465827928635618355364693232045100301064080279045981087229870022728980572239010951801102003168888139991137768454706074683057621603635689275637315912641565899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G024082F02AtanSeries.lo) = N3.frac (4191351476590213468465827928635618355364693232045100301064080279045981087229870022728980572239010951801102003168888139991137768454706074683057621603635689275637315912641565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6072765306016880215508591815592972984402645520316824451314471857222333995910733620112777203648876876562427087202043253287477495716990819423567111015584418951237 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4191351476603623958162059973439127655648430747419064985630957501695239614081262448801997335016720656500627131956474045816010783953299906445882851034214939368386663323260660533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G024082F02AtanSeries.hi) = N3.frac (4191351476603623958162059973439127655648430747419064985630957501695239614081262448801997335016720656500627131956474045816010783953299906445882851034214939368386663323260660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082F02AtanShifted.lo = N3.frac (4191351476590213468465827928635618355364693232045100301064080279045981087229870022728980572239010951801102003168888139991137768454706074683057621603635689275637315912641565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60970b14792d6474
  have hBridge21 : q11EdgeS005G024082F02AtanShifted.hi = N3.frac (4191351476603623958162059973439127655648430747419064985630957501695239614081262448801997335016720656500627131956474045816010783953299906445882851034214939368386663323260660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_088bd5d438229d4f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4191351476590213468465827928635618355364693232045100301064080279045981087229870022728980572239010951801102003168888139991137768454706074683057621603635689275637315912641565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4191351476590213468465827928635618355364693232045100301064080279045981087229870022728980572239010951801102003168888139991137768454706074683057621603635689275637315912641565899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G024082F02AtanSeries.lo) = q11EdgeS005G024082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4191351476603623958162059973439127655648430747419064985630957501695239614081262448801997335016720656500627131956474045816010783953299906445882851034214939368386663323260660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4191351476603623958162059973439127655648430747419064985630957501695239614081262448801997335016720656500627131956474045816010783953299906445882851034214939368386663323260660533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G024082F02AtanSeries.hi) = q11EdgeS005G024082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_40d70219cba769ab : q11EdgeS005G024082F02AtanPositive.lo = N3.frac (18970021501856872971810908654426270801281002066512861572256824824977377540103439203806608612683166694986049694041379048594218431506432188961220920944400004775098256408885351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9bf3f3c94b8f17ca : q11EdgeS005G024082F02AtanPositive.hi = N3.frac (18970021501870283461580865639196120956832111646833625858729501368108640993675969059717570548890400682347933273483375130798522292348288992423351246035533958632891195582136167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082F02AtanPositive_exact : atanP q11EdgeS005G024082F02AtanMagnitude = q11EdgeS005G024082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082F02AtanMagnitude q11EdgeS005G024082F02AtanReduced q11EdgeS005G024082F02AtanShifted q11EdgeS005G024082F02AtanPositive
    q11EdgeS005G024082F02AtanReduced_exact q11EdgeS005G024082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F02AtanMagnitude = N3.frac (97996967096338487721869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F02AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 28631571051950000000000 < (97996967096338487721869 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G024082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G024082F02AtanShifted.lo = N3.frac (4191351476590213468465827928635618355364693232045100301064080279045981087229870022728980572239010951801102003168888139991137768454706074683057621603635689275637315912641565899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60970b14792d6474
  have hBridge24 : q11EdgeS005G024082F02AtanShifted.hi = N3.frac (4191351476603623958162059973439127655648430747419064985630957501695239614081262448801997335016720656500627131956474045816010783953299906445882851034214939368386663323260660533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_088bd5d438229d4f
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4191351476603623958162059973439127655648430747419064985630957501695239614081262448801997335016720656500627131956474045816010783953299906445882851034214939368386663323260660533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18970021501856872971810908654426270801281002066512861572256824824977377540103439203806608612683166694986049694041379048594218431506432188961220920944400004775098256408885351627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082F02AtanShifted.hi) = N3.frac (18970021501856872971810908654426270801281002066512861572256824824977377540103439203806608612683166694986049694041379048594218431506432188961220920944400004775098256408885351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4191351476590213468465827928635618355364693232045100301064080279045981087229870022728980572239010951801102003168888139991137768454706074683057621603635689275637315912641565899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18970021501870283461580865639196120956832111646833625858729501368108640993675969059717570548890400682347933273483375130798522292348288992423351246035533958632891195582136167221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082F02AtanShifted.lo) = N3.frac (18970021501870283461580865639196120956832111646833625858729501368108640993675969059717570548890400682347933273483375130798522292348288992423351246035533958632891195582136167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G024082F02AtanPositive.lo = N3.frac (18970021501856872971810908654426270801281002066512861572256824824977377540103439203806608612683166694986049694041379048594218431506432188961220920944400004775098256408885351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40d70219cba769ab
  have hBridge46 : q11EdgeS005G024082F02AtanPositive.hi = N3.frac (18970021501870283461580865639196120956832111646833625858729501368108640993675969059717570548890400682347933273483375130798522292348288992423351246035533958632891195582136167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bf3f3c94b8f17ca
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18970021501856872971810908654426270801281002066512861572256824824977377540103439203806608612683166694986049694041379048594218431506432188961220920944400004775098256408885351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18970021501856872971810908654426270801281002066512861572256824824977377540103439203806608612683166694986049694041379048594218431506432188961220920944400004775098256408885351627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082F02AtanShifted.hi) = q11EdgeS005G024082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18970021501870283461580865639196120956832111646833625858729501368108640993675969059717570548890400682347933273483375130798522292348288992423351246035533958632891195582136167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18970021501870283461580865639196120956832111646833625858729501368108640993675969059717570548890400682347933273483375130798522292348288992423351246035533958632891195582136167221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082F02AtanShifted.lo) = q11EdgeS005G024082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G024082F02AtanValue_exact : atanI q11EdgeS005G024082F02AtanArgument = q11EdgeS005G024082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082F02AtanArgument q11EdgeS005G024082F02AtanMagnitude q11EdgeS005G024082F02AtanPositive q11EdgeS005G024082F02AtanValue
    q11EdgeS005G024082F02AtanMagnitude_exact q11EdgeS005G024082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F02AtanArgument = N3.frac (97996967096338487721869) (28631571051950000000000) := by simp only [q11EdgeS005G024082F02AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28631571051950000000000 ≤ (97996967096338487721869 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G024082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082F02AtanPositive.lo = N3.frac (18970021501856872971810908654426270801281002066512861572256824824977377540103439203806608612683166694986049694041379048594218431506432188961220920944400004775098256408885351627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40d70219cba769ab
  have hBridge10 : q11EdgeS005G024082F02AtanPositive.hi = N3.frac (18970021501870283461580865639196120956832111646833625858729501368108640993675969059717570548890400682347933273483375130798522292348288992423351246035533958632891195582136167221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bf3f3c94b8f17ca
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1414566036267 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18970021501856872971810908654426270801281002066512861572256824824977377540103439203806608612683166694986049694041379048594218431506432188961220920944400004775098256408885351627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10507401523224656038433857081837629221628828734826710909378655441624918969476966405346642990493611376144067836169998754912938410895858900953971068333645430472957197164899991552 rfl
  have hInt13 : (18970021501856872971810908654426270801281002066512861572256824824977377540103439203806608612683166694986049694041379048594218431506432188961220920944400004775098256408885351627 : Int) * 1099511627776 < ((1414566036267 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4237586470043515015040555907522291159531035361574274434848830525964115716427890127125047140388423899742101232482595584948080721215081852054747284192698761527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G024082F02AtanPositive.lo) = N3.frac (1414566036267) 1099511627776 := root129_rdn_cert (1414566036267 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1414566036269 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18970021501870283461580865639196120956832111646833625858729501368108640993675969059717570548890400682347933273483375130798522292348288992423351246035533958632891195582136167221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10507402966195285090758229350085005861900721470405488850939321347067588634592603674067465970387202509932420886586248642203278967731944261550001867652090611613317128443444330495 rfl
  have hInt17 : (18970021501870283461580865639196120956832111646833625858729501368108640993675969059717570548890400682347933273483375130798522292348288992423351246035533958632891195582136167221 : Int) * 1099511627776 ≤ (1414566036269 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4237585027072885962716183639274914519259142625995496493288164620521446051312252858404224160494832765953748182066345697657740164378996491458716484874253580386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G024082F02AtanPositive.hi) = N3.frac (1414566036269) 1099511627776 := root129_rup_cert (1414566036269 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G024082F02AtanValue.lo = N3.frac (1414566036267) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G024082F02AtanValue.hi = N3.frac (1414566036269) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1414566036267 : Int) * 1099511627776 = (1414566036267 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G024082F02AtanPositive.lo) = q11EdgeS005G024082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1414566036269 : Int) * 1099511627776 = (1414566036269 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G024082F02AtanPositive.hi) = q11EdgeS005G024082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G024082F02 : EV := ⟨⟨((1220998896011 : Rat) / 1099511627776), ((76312431001 : Rat) / 68719476736)⟩, ⟨((2276117111309 : Rat) / 2199023255552), ((2276117111311 : Rat) / 2199023255552)⟩, ⟨((1414566036267 : Rat) / 1099511627776), ((1414566036269 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G024082F02AtU_exact : edge q11EdgeS005G024082F02U q11EdgeS005G024082Y = q11EdgeS005G024082F02 := by
  refine q11Edge082_exact q11EdgeS005G024082F02U q11EdgeS005G024082Y q11EdgeS005G024082F02LogArgument q11EdgeS005G024082F02AtanArgument q11EdgeS005G024082F02LogValue q11EdgeS005G024082F02AtanValue q11EdgeS005G024082F02
    q11EdgeS005G024082F02LogArgument_exact q11EdgeS005G024082F02AtanArgument_exact q11EdgeS005G024082F02LogValue_exact q11EdgeS005G024082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082F02U = N3.frac (97996967096338487721869) (36264348921754399405000) := by simp only [q11EdgeS005G024082F02U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 36264348921754399405000 ≤ (97996967096338487721869 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G024082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082F02LogValue.lo = N3.frac (2276117111309) (1099511627776) := by simp only [q11EdgeS005G024082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082F02LogValue.hi = N3.frac (2276117111311) (1099511627776) := by simp only [q11EdgeS005G024082F02LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (2276117111309 : Int) * (2199023255552 : Int) = (2276117111309 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.lo) = N3.frac (2276117111309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (2276117111311 : Int) * (2199023255552 : Int) = (2276117111311 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.hi) = N3.frac (2276117111311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082F02AtanValue.lo = N3.frac (1414566036267) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082F02AtanValue.hi = N3.frac (1414566036269) (1099511627776) := by simp only [q11EdgeS005G024082F02AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((2276117111309 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (77093855757 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.lo) - (1 : Rat)) = N3.frac (77093855757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (97996967096338487721869 : Int) * (77093855757 : Int) * (79746146626390020294961591746560000 : Int) = (7554964045948594495277284220449833 : Int) * 36264348921754399405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.lo) - (1 : Rat))) = N3.frac (7554964045948594495277284220449833) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (1414566036267 : Int) * (62301677051867203355438743552 : Int) = (63283199961021704751672890625 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082F02AtanValue.lo) = N3.frac (63283199961021704751672890625) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((7554964045948594495277284220449833 : Int) * 62301677051867203355438743552 + (63283199961021704751672890625 : Int) * 79746146626390020294961591746560000) * (79746146626390020294961591746560000 : Int) = (88557459996056376577418584220449833 : Int) * 79746146626390020294961591746560000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F02AtanValue.lo)) = N3.frac (88557459996056376577418584220449833) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((2276117111311 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (77093855759 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.hi) - (1 : Rat)) = N3.frac (77093855759) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (97996967096338487721869 : Int) * (77093855759 : Int) * (79746146626390020294961591746560000 : Int) = (7554964046144588429469961195893571 : Int) * 36264348921754399405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.hi) - (1 : Rat))) = N3.frac (7554964046144588429469961195893571) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (1414566036269 : Int) * (62301677051867203355438743552 : Int) = (63283199961111178411210234375 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082F02AtanValue.hi) = N3.frac (63283199961111178411210234375) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((7554964046144588429469961195893571 : Int) * 62301677051867203355438743552 + (63283199961111178411210234375 : Int) * 79746146626390020294961591746560000) * (79746146626390020294961591746560000 : Int) = (88557459996366896795819061195893571 : Int) * 79746146626390020294961591746560000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F02AtanValue.hi)) = N3.frac (88557459996366896795819061195893571) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (79746146626390020294961591746560000 : Nat) := by decide +kernel
  have hInt79 : (1220998896011 : Int) * 79746146626390020294961591746560000 ≤ (88557459996056376577418584220449833 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (88557459996056376577418584220449833 : Int) * 1099511627776 < ((1220998896011 : Int)+1) * 79746146626390020294961591746560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F02AtanValue.lo))) = N3.frac (1220998896011) 1099511627776 := root129_rdn_cert (1220998896011 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (79746146626390020294961591746560000 : Nat) := by decide +kernel
  have hInt83 : ((1220998896016 : Int)-1) * 79746146626390020294961591746560000 < (88557459996366896795819061195893571 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (88557459996366896795819061195893571 : Int) * 1099511627776 ≤ (1220998896016 : Int) * 79746146626390020294961591746560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F02AtanValue.hi))) = N3.frac (1220998896016) 1099511627776 := root129_rup_cert (1220998896016 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082F02.g.lo = N3.frac (1220998896011) (1099511627776) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1220998896011 : Int) * 1099511627776 = (1220998896011 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F02AtanValue.lo))) = q11EdgeS005G024082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082F02.g.hi = N3.frac (76312431001) (68719476736) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1220998896016 : Int) * 68719476736 = (76312431001 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082F02AtanValue.hi))) = q11EdgeS005G024082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082F02.l.lo = N3.frac (2276117111309) (2199023255552) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (2276117111309 : Int) * 2199023255552 = (2276117111309 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.lo) = q11EdgeS005G024082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082F02.l.hi = N3.frac (2276117111311) (2199023255552) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (2276117111311 : Int) * 2199023255552 = (2276117111311 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082F02LogValue.hi) = q11EdgeS005G024082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082F02.a.lo = N3.frac (1414566036267) (1099511627776) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1414566036267 : Int) * 1099511627776 = (1414566036267 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082F02AtanValue.lo = q11EdgeS005G024082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082F02.a.hi = N3.frac (1414566036269) (1099511627776) := by simp only [q11EdgeS005G024082F02, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1414566036269 : Int) * 1099511627776 = (1414566036269 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082F02AtanValue.hi = q11EdgeS005G024082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082F02_exact : edge (q11EdgeS005G024082X + frequencyEdge 2) q11EdgeS005G024082Y = q11EdgeS005G024082F02 := by
  rw [q11EdgeS005G024082F02U_exact]
  exact q11EdgeS005G024082F02AtU_exact

end Li2Lean.P0.Q11Data
end
