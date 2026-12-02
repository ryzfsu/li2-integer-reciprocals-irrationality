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

def q11EdgeS005G024082P00U : Rat := ((-1729992438486110641881 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082P00LogArgument : Rat := ((822759734740080348912009715747905957831218161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082P00AtanArgument : Rat := ((-1729992438486110641881 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082P00U_exact : q11EdgeS005G024082X - pinnedEdge 0 = q11EdgeS005G024082P00U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 32 - (8 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (-1729992438486110641881 : Int) * 36264348921754399405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X - pinnedEdge 0) = N3.frac (-1729992438486110641881) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082P00U = N3.frac (-1729992438486110641881) (36264348921754399405000) := by simp only [q11EdgeS005G024082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1729992438486110641881 : Int) * 36264348921754399405000 = (-1729992438486110641881 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X - pinnedEdge 0) = q11EdgeS005G024082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082P00LogArgument_exact : q11EdgeS005G024082P00U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082P00LogArgument := by
  have hBridge1 : q11EdgeS005G024082P00U = N3.frac (-1729992438486110641881) (36264348921754399405000) := by simp only [q11EdgeS005G024082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1729992438486110641881 : Int) * (-1729992438486110641881 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (2992873837219119313207215747905957831218161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P00U * q11EdgeS005G024082P00U) = N3.frac (2992873837219119313207215747905957831218161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00U ^ 2) = (q11EdgeS005G024082P00U * q11EdgeS005G024082P00U) := pow_two q11EdgeS005G024082P00U
  have hBridge8 : (q11EdgeS005G024082P00U ^ 2) = N3.frac (2992873837219119313207215747905957831218161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2992873837219119313207215747905957831218161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (822759734740080348912009715747905957831218161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082P00U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (822759734740080348912009715747905957831218161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082P00LogArgument = N3.frac (822759734740080348912009715747905957831218161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (822759734740080348912009715747905957831218161 : Int) * 1315103002718749470738998702472264354025000000 = (822759734740080348912009715747905957831218161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082P00U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082P00AtanArgument_exact : q11EdgeS005G024082P00U / q11EdgeS005G024082Y = q11EdgeS005G024082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G024082P00U = N3.frac (-1729992438486110641881) (36264348921754399405000) := by simp only [q11EdgeS005G024082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1729992438486110641881 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (-1729992438486110641881 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P00U / q11EdgeS005G024082Y) = N3.frac (-1729992438486110641881) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082P00AtanArgument = N3.frac (-1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1729992438486110641881 : Int) * 28631571051950000000000 = (-1729992438486110641881 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P00U / q11EdgeS005G024082Y) = q11EdgeS005G024082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082P00LogK : Int := -1
def q11EdgeS005G024082P00LogDown : Rat := ((1375761280055 : Rat) / 1099511627776)
def q11EdgeS005G024082P00LogUp : Rat := ((171970160007 : Rat) / 137438953472)
def q11EdgeS005G024082P00LogY : Rat := ((276249652279 : Rat) / 2475272907831)
theorem q11EdgeS005G024082P00LogK_exact : logRed q11EdgeS005G024082P00LogArgument = q11EdgeS005G024082P00LogK := by
  have hBridge1 : q11EdgeS005G024082P00LogArgument = N3.frac (822759734740080348912009715747905957831218161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (455399012101083041021339145664079357406831441 : Int) * 822759734740080348912009715747905957831218161 + (-284908459354580592267870004461671418866296409 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082P00LogArgument.num = (822759734740080348912009715747905957831218161 : Int) ∧ q11EdgeS005G024082P00LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (455399012101083041021339145664079357406831441) (-284908459354580592267870004461671418866296409) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 822759734740080348912009715747905957831218161 := by decide +kernel
  have hInt6 : (822759734740080348912009715747905957831218161 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 822759734740080348912009715747905957831218161 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (822759734740080348912009715747905957831218161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (822759734740080348912009715747905957831218161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P00LogArgument / pow2z (0 : Int)) = N3.frac (822759734740080348912009715747905957831218161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (822759734740080348912009715747905957831218161 : Int) * 3 ≤ (4 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082P00LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (822759734740080348912009715747905957831218161 : Int) * 3 < (2 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G024082P00LogArgument / pow2z (0 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 149 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082P00LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 822759734740080348912009715747905957831218161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G024082P00LogArgument 0 he hBridge42 hBridge46
theorem q11EdgeS005G024082P00LogDown_exact : rdn (q11EdgeS005G024082P00LogArgument / pow2z q11EdgeS005G024082P00LogK) = q11EdgeS005G024082P00LogDown := by
  have hInt1 : (-1 : Int) < 0 := by decide +kernel
  have hInt2 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS005G024082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G024082P00LogK]
  have hBridge9 : pow2z q11EdgeS005G024082P00LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G024082P00LogArgument = N3.frac (822759734740080348912009715747905957831218161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (657551501359374735369499351236132177012500000 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (822759734740080348912009715747905957831218161 : Int) * 2 * (657551501359374735369499351236132177012500000 : Int) = (822759734740080348912009715747905957831218161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P00LogArgument / pow2z q11EdgeS005G024082P00LogK) = N3.frac (822759734740080348912009715747905957831218161) (657551501359374735369499351236132177012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (657551501359374735369499351236132177012500000 : Nat) := by decide +kernel
  have hInt18 : (1375761280055 : Int) * 657551501359374735369499351236132177012500000 ≤ (822759734740080348912009715747905957831218161 : Int) * 1099511627776 := by decide +kernel
  have hInt19 : (822759734740080348912009715747905957831218161 : Int) * 1099511627776 < ((1375761280055 : Int)+1) * 657551501359374735369499351236132177012500000 := by decide +kernel
  have hBridge20 : (rdn (q11EdgeS005G024082P00LogArgument / pow2z q11EdgeS005G024082P00LogK)) = N3.frac (1375761280055) 1099511627776 := root129_rdn_cert (1375761280055 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P00LogDown = N3.frac (1375761280055) (1099511627776) := by simp only [q11EdgeS005G024082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1375761280055 : Int) * 1099511627776 = (1375761280055 : Int) * 1099511627776 := by decide +kernel
  have hBridge25 : (rdn (q11EdgeS005G024082P00LogArgument / pow2z q11EdgeS005G024082P00LogK)) = q11EdgeS005G024082P00LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS005G024082P00LogUp_exact : rup (q11EdgeS005G024082P00LogArgument / pow2z q11EdgeS005G024082P00LogK) = q11EdgeS005G024082P00LogUp := by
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
  have hBridge15 : pow2z q11EdgeS005G024082P00LogK = pow2z (-1 : Int) := by simp only [q11EdgeS005G024082P00LogK]
  have hBridge16 : pow2z q11EdgeS005G024082P00LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS005G024082P00LogArgument = N3.frac (822759734740080348912009715747905957831218161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt18 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (657551501359374735369499351236132177012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (822759734740080348912009715747905957831218161 : Int) * 2 * (657551501359374735369499351236132177012500000 : Int) = (822759734740080348912009715747905957831218161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G024082P00LogArgument / pow2z q11EdgeS005G024082P00LogK) = N3.frac (822759734740080348912009715747905957831218161) (657551501359374735369499351236132177012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (657551501359374735369499351236132177012500000 : Nat) := by decide +kernel
  have hInt25 : ((1375761280056 : Int)-1) * 657551501359374735369499351236132177012500000 < (822759734740080348912009715747905957831218161 : Int) * 1099511627776 := by decide +kernel
  have hInt26 : (822759734740080348912009715747905957831218161 : Int) * 1099511627776 ≤ (1375761280056 : Int) * 657551501359374735369499351236132177012500000 := by decide +kernel
  have hBridge27 : (rup (q11EdgeS005G024082P00LogArgument / pow2z q11EdgeS005G024082P00LogK)) = N3.frac (1375761280056) 1099511627776 := root129_rup_cert (1375761280056 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS005G024082P00LogUp = N3.frac (171970160007) (137438953472) := by simp only [q11EdgeS005G024082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt29 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1375761280056 : Int) * 137438953472 = (171970160007 : Int) * 1099511627776 := by decide +kernel
  have hBridge32 : (rup (q11EdgeS005G024082P00LogArgument / pow2z q11EdgeS005G024082P00LogK)) = q11EdgeS005G024082P00LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS005G024082P00LogY_exact : logCoordinate q11EdgeS005G024082P00LogDown = q11EdgeS005G024082P00LogY := by
  have hBridge1 : q11EdgeS005G024082P00LogDown = N3.frac (1375761280055) (1099511627776) := by simp only [q11EdgeS005G024082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1375761280055 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (276249652279 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082P00LogDown - (1 : Rat)) = N3.frac (276249652279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1375761280055 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2475272907831 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P00LogDown + (1 : Rat)) = N3.frac (2475272907831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (276249652279 : Int) * 1099511627776 * (2475272907831 : Int) = (276249652279 : Int) * 1099511627776 * (2475272907831 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082P00LogDown - (1 : Rat)) / (q11EdgeS005G024082P00LogDown + (1 : Rat))) = N3.frac (276249652279) (2475272907831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082P00LogDown = ((q11EdgeS005G024082P00LogDown - (1 : Rat)) / (q11EdgeS005G024082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082P00LogDown = N3.frac (276249652279) (2475272907831) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (276249652279 : Int) * 2475272907831 = (276249652279 : Int) * 2475272907831 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082P00LogDown = q11EdgeS005G024082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082P00LogH0 : Rat := ((1112713272849755461273038010783758814917800482300586736290422799079945297367210611543287214656106962075022530385686198357163844 : Rat) / 1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795)
def q11EdgeS005G024082P00LogH1 : Rat := ((60738684936585553965556729630904481152226992272810526327422922126127347262817460125733891825680491289 : Rat) / 180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595)
def q11EdgeS005G024082P00LogH2 : Rat := ((5956514213960993880501961876012579389154759870919628074851092547381580421664 : Rat) / 29517393537393857727978826304575314860941259141264996721857175061419083878395)
def q11EdgeS005G024082P00LogH3 : Rat := ((138993098410994096730102447744470814757483377597917 : Rat) / 963522419229027045382348080499585474262099921029839)
def q11EdgeS005G024082P00LogH4 : Rat := ((2521613351263773782274620 : Rat) / 22465578550221158810790057)
def q11EdgeS005G024082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P00LogP1 : Rat := ((76313870384268409893841 : Rat) / 6126975968242134221124561)
def q11EdgeS005G024082P00LogP2 : Rat := ((5823806813026919103152802591680999736889733281 : Rat) / 37539834515416638131779795344139693802419477442721)
def q11EdgeS005G024082P00LogP3 : Rat := ((444437238272355594509291550620235629268575935715680372145476014622321 : Rat) / 230005663927744345932302542633054401513827993308558416014471493985083770481)
def q11EdgeS005G024082P00LogP4 : Rat := ((33916725795458760281683007665066278007130876405426332495665433580915348097734452943319024961 : Rat) / 1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841)
def q11EdgeS005G024082P00LogP5 : Rat := ((2588316616213412712723877768454246427949689558692151963911672913704642378426854731034115835442139124503977639165201 : Rat) / 8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801)
def q11EdgeS005G024082P00LogP6 : Rat := ((197524458763158580429292574049299061798724268117462675161723919008493067516208647983757119974913674118632109435393536397217753404271427041 : Rat) / 52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361)
theorem q11EdgeS005G024082P00LogH6_exact : hsum (q11EdgeS005G024082P00LogY ^ 2) 6 0 = q11EdgeS005G024082P00LogH6 := by
  have hBridge1 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge8 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082P00LogH5_exact : hsum (q11EdgeS005G024082P00LogY ^ 2) 5 1 = q11EdgeS005G024082P00LogH5 := by
  have hBridge1 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge8 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76313870384268409893841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6126975968242134221124561 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH6)) = q11EdgeS005G024082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 5 0 q11EdgeS005G024082P00LogH6 q11EdgeS005G024082P00LogH5 q11EdgeS005G024082P00LogH6_exact hBridge32
theorem q11EdgeS005G024082P00LogH4_exact : hsum (q11EdgeS005G024082P00LogY ^ 2) 4 2 = q11EdgeS005G024082P00LogH4 := by
  have hBridge1 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge8 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P00LogH4 = N3.frac (2521613351263773782274620) (22465578550221158810790057) := by simp only [q11EdgeS005G024082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (67396735650663476432370171 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76313870384268409893841 : Int) * (1 : Int) * (67396735650663476432370171 : Int) = (76313870384268409893841 : Int) * 6126975968242134221124561 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH5) = N3.frac (76313870384268409893841) (67396735650663476432370171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67396735650663476432370171 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (22465578550221158810790057 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 67396735650663476432370171 + (76313870384268409893841 : Int) * 9) * (22465578550221158810790057 : Int) = (2521613351263773782274620 : Int) * 9 * 67396735650663476432370171 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH5)) = N3.frac (2521613351263773782274620) (22465578550221158810790057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22465578550221158810790057 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22465578550221158810790057 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2521613351263773782274620 : Int) * 22465578550221158810790057 = (2521613351263773782274620 : Int) * 22465578550221158810790057 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH5)) = q11EdgeS005G024082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 4 1 q11EdgeS005G024082P00LogH5 q11EdgeS005G024082P00LogH4 q11EdgeS005G024082P00LogH5_exact hBridge32
theorem q11EdgeS005G024082P00LogH3_exact : hsum (q11EdgeS005G024082P00LogY ^ 2) 3 3 = q11EdgeS005G024082P00LogH3 := by
  have hBridge1 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge8 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P00LogH3 = N3.frac (138993098410994096730102447744470814757483377597917) (963522419229027045382348080499585474262099921029839) := by simp only [q11EdgeS005G024082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P00LogH4 = N3.frac (2521613351263773782274620) (22465578550221158810790057) := by simp only [q11EdgeS005G024082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (22465578550221158810790057 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (137646059889861006483192582928512210608871417289977 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76313870384268409893841 : Int) * (2521613351263773782274620 : Int) * (137646059889861006483192582928512210608871417289977 : Int) = (192434074447584320987123545136943449801708615420 : Int) * 6126975968242134221124561 * 22465578550221158810790057 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH4) = N3.frac (192434074447584320987123545136943449801708615420) (137646059889861006483192582928512210608871417289977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (137646059889861006483192582928512210608871417289977 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (963522419229027045382348080499585474262099921029839 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 137646059889861006483192582928512210608871417289977 + (192434074447584320987123545136943449801708615420 : Int) * 7) * (963522419229027045382348080499585474262099921029839 : Int) = (138993098410994096730102447744470814757483377597917 : Int) * 7 * 137646059889861006483192582928512210608871417289977 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH4)) = N3.frac (138993098410994096730102447744470814757483377597917) (963522419229027045382348080499585474262099921029839) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (963522419229027045382348080499585474262099921029839 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (963522419229027045382348080499585474262099921029839 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (138993098410994096730102447744470814757483377597917 : Int) * 963522419229027045382348080499585474262099921029839 = (138993098410994096730102447744470814757483377597917 : Int) * 963522419229027045382348080499585474262099921029839 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH4)) = q11EdgeS005G024082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 3 2 q11EdgeS005G024082P00LogH4 q11EdgeS005G024082P00LogH3 q11EdgeS005G024082P00LogH4_exact hBridge32
theorem q11EdgeS005G024082P00LogH2_exact : hsum (q11EdgeS005G024082P00LogY ^ 2) 2 4 = q11EdgeS005G024082P00LogH2 := by
  have hBridge1 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge8 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P00LogH2 = N3.frac (5956514213960993880501961876012579389154759870919628074851092547381580421664) (29517393537393857727978826304575314860941259141264996721857175061419083878395) := by simp only [q11EdgeS005G024082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P00LogH3 = N3.frac (138993098410994096730102447744470814757483377597917) (963522419229027045382348080499585474262099921029839) := by simp only [q11EdgeS005G024082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (963522419229027045382348080499585474262099921029839 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5903478707478771545595765260915062972188251828252999344371435012283816775679 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76313870384268409893841 : Int) * (138993098410994096730102447744470814757483377597917 : Int) * (5903478707478771545595765260915062972188251828252999344371435012283816775679 : Int) = (10607101296444466981239323019503283393301608533325746095931507019552729197 : Int) * 6126975968242134221124561 * 963522419229027045382348080499585474262099921029839 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH3) = N3.frac (10607101296444466981239323019503283393301608533325746095931507019552729197) (5903478707478771545595765260915062972188251828252999344371435012283816775679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5903478707478771545595765260915062972188251828252999344371435012283816775679 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (29517393537393857727978826304575314860941259141264996721857175061419083878395 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5903478707478771545595765260915062972188251828252999344371435012283816775679 + (10607101296444466981239323019503283393301608533325746095931507019552729197 : Int) * 5) * (29517393537393857727978826304575314860941259141264996721857175061419083878395 : Int) = (5956514213960993880501961876012579389154759870919628074851092547381580421664 : Int) * 5 * 5903478707478771545595765260915062972188251828252999344371435012283816775679 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH3)) = N3.frac (5956514213960993880501961876012579389154759870919628074851092547381580421664) (29517393537393857727978826304575314860941259141264996721857175061419083878395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29517393537393857727978826304575314860941259141264996721857175061419083878395 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (29517393537393857727978826304575314860941259141264996721857175061419083878395 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5956514213960993880501961876012579389154759870919628074851092547381580421664 : Int) * 29517393537393857727978826304575314860941259141264996721857175061419083878395 = (5956514213960993880501961876012579389154759870919628074851092547381580421664 : Int) * 29517393537393857727978826304575314860941259141264996721857175061419083878395 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH3)) = q11EdgeS005G024082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 2 3 q11EdgeS005G024082P00LogH3 q11EdgeS005G024082P00LogH2 q11EdgeS005G024082P00LogH3_exact hBridge32
theorem q11EdgeS005G024082P00LogH1_exact : hsum (q11EdgeS005G024082P00LogY ^ 2) 1 5 = q11EdgeS005G024082P00LogH1 := by
  have hBridge1 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge8 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P00LogH1 = N3.frac (60738684936585553965556729630904481152226992272810526327422922126127347262817460125733891825680491289) (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595) := by simp only [q11EdgeS005G024082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P00LogH2 = N3.frac (5956514213960993880501961876012579389154759870919628074851092547381580421664) (29517393537393857727978826304575314860941259141264996721857175061419083878395) := by simp only [q11EdgeS005G024082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (29517393537393857727978826304575314860941259141264996721857175061419083878395 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76313870384268409893841 : Int) * (5956514213960993880501961876012579389154759870919628074851092547381580421664 : Int) * (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 : Int) = (454564653666271717576275581391313844484399005744228681509347110996280291840464117862473638256571424 : Int) * 6126975968242134221124561 * 29517393537393857727978826304575314860941259141264996721857175061419083878395 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH2) = N3.frac (454564653666271717576275581391313844484399005744228681509347110996280291840464117862473638256571424) (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 + (454564653666271717576275581391313844484399005744228681509347110996280291840464117862473638256571424 : Int) * 3) * (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 : Int) = (60738684936585553965556729630904481152226992272810526327422922126127347262817460125733891825680491289 : Int) * 3 * 180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH2)) = N3.frac (60738684936585553965556729630904481152226992272810526327422922126127347262817460125733891825680491289) (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (60738684936585553965556729630904481152226992272810526327422922126127347262817460125733891825680491289 : Int) * 180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 = (60738684936585553965556729630904481152226992272810526327422922126127347262817460125733891825680491289 : Int) * 180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH2)) = q11EdgeS005G024082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 1 4 q11EdgeS005G024082P00LogH2 q11EdgeS005G024082P00LogH1 q11EdgeS005G024082P00LogH2_exact hBridge32
theorem q11EdgeS005G024082P00LogH0_exact : hsum (q11EdgeS005G024082P00LogY ^ 2) 0 6 = q11EdgeS005G024082P00LogH0 := by
  have hBridge1 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge8 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P00LogH0 = N3.frac (1112713272849755461273038010783758814917800482300586736290422799079945297367210611543287214656106962075022530385686198357163844) (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795) := by simp only [q11EdgeS005G024082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P00LogH1 = N3.frac (60738684936585553965556729630904481152226992272810526327422922126127347262817460125733891825680491289) (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595) := by simp only [q11EdgeS005G024082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (76313870384268409893841 : Int) * (60738684936585553965556729630904481152226992272810526327422922126127347262817460125733891825680491289 : Int) * (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 : Int) = (4635204129561506088830204339808685993706515872152312505898452224566059001027392685978604340059767619243333763320465215251049 : Int) * 6126975968242134221124561 * 180852360848757846743941362148539501923227779801198892937740725045393200912930988023614254562271759595 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH1) = N3.frac (4635204129561506088830204339808685993706515872152312505898452224566059001027392685978604340059767619243333763320465215251049) (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 + (4635204129561506088830204339808685993706515872152312505898452224566059001027392685978604340059767619243333763320465215251049 : Int) * 1) * (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 : Int) = (1112713272849755461273038010783758814917800482300586736290422799079945297367210611543287214656106962075022530385686198357163844 : Int) * 1 * 1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH1)) = N3.frac (1112713272849755461273038010783758814917800482300586736290422799079945297367210611543287214656106962075022530385686198357163844) (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1112713272849755461273038010783758814917800482300586736290422799079945297367210611543287214656106962075022530385686198357163844 : Int) * 1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 = (1112713272849755461273038010783758814917800482300586736290422799079945297367210611543287214656106962075022530385686198357163844 : Int) * 1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P00LogY ^ 2) * q11EdgeS005G024082P00LogH1)) = q11EdgeS005G024082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 0 5 q11EdgeS005G024082P00LogH1 q11EdgeS005G024082P00LogH0 q11EdgeS005G024082P00LogH1_exact hBridge32
theorem q11EdgeS005G024082P00LogP0_exact : (q11EdgeS005G024082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P00LogP0 := by
  have hBridge1 : q11EdgeS005G024082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082P00LogP1_exact : (q11EdgeS005G024082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P00LogP1 := by
  have hBridge1 : q11EdgeS005G024082P00LogP1 = N3.frac (76313870384268409893841) (6126975968242134221124561) := by simp only [q11EdgeS005G024082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge10 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (76313870384268409893841 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 1 * 6126975968242134221124561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P00LogP0 * (q11EdgeS005G024082P00LogY ^ 2)) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (76313870384268409893841 : Int) * 6126975968242134221124561 = (76313870384268409893841 : Int) * 6126975968242134221124561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P00LogP0 * (q11EdgeS005G024082P00LogY ^ 2)) = q11EdgeS005G024082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 0 q11EdgeS005G024082P00LogP0 q11EdgeS005G024082P00LogP1 q11EdgeS005G024082P00LogP0_exact hBridge19
theorem q11EdgeS005G024082P00LogP2_exact : (q11EdgeS005G024082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P00LogP2 := by
  have hBridge1 : q11EdgeS005G024082P00LogP2 = N3.frac (5823806813026919103152802591680999736889733281) (37539834515416638131779795344139693802419477442721) := by simp only [q11EdgeS005G024082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P00LogP1 = N3.frac (76313870384268409893841) (6126975968242134221124561) := by simp only [q11EdgeS005G024082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge10 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge9.trans hBridge8
  have hInt11 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37539834515416638131779795344139693802419477442721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (76313870384268409893841 : Int) * (76313870384268409893841 : Int) * (37539834515416638131779795344139693802419477442721 : Int) = (5823806813026919103152802591680999736889733281 : Int) * 6126975968242134221124561 * 6126975968242134221124561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P00LogP1 * (q11EdgeS005G024082P00LogY ^ 2)) = N3.frac (5823806813026919103152802591680999736889733281) (37539834515416638131779795344139693802419477442721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37539834515416638131779795344139693802419477442721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37539834515416638131779795344139693802419477442721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5823806813026919103152802591680999736889733281 : Int) * 37539834515416638131779795344139693802419477442721 = (5823806813026919103152802591680999736889733281 : Int) * 37539834515416638131779795344139693802419477442721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P00LogP1 * (q11EdgeS005G024082P00LogY ^ 2)) = q11EdgeS005G024082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 1 q11EdgeS005G024082P00LogP1 q11EdgeS005G024082P00LogP2 q11EdgeS005G024082P00LogP1_exact hBridge19
theorem q11EdgeS005G024082P00LogP3_exact : (q11EdgeS005G024082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P00LogP3 := by
  have hBridge1 : q11EdgeS005G024082P00LogP3 = N3.frac (444437238272355594509291550620235629268575935715680372145476014622321) (230005663927744345932302542633054401513827993308558416014471493985083770481) := by simp only [q11EdgeS005G024082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P00LogP2 = N3.frac (5823806813026919103152802591680999736889733281) (37539834515416638131779795344139693802419477442721) := by simp only [q11EdgeS005G024082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge10 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge9.trans hBridge8
  have hInt11 : (37539834515416638131779795344139693802419477442721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (230005663927744345932302542633054401513827993308558416014471493985083770481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5823806813026919103152802591680999736889733281 : Int) * (76313870384268409893841 : Int) * (230005663927744345932302542633054401513827993308558416014471493985083770481 : Int) = (444437238272355594509291550620235629268575935715680372145476014622321 : Int) * 37539834515416638131779795344139693802419477442721 * 6126975968242134221124561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P00LogP2 * (q11EdgeS005G024082P00LogY ^ 2)) = N3.frac (444437238272355594509291550620235629268575935715680372145476014622321) (230005663927744345932302542633054401513827993308558416014471493985083770481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230005663927744345932302542633054401513827993308558416014471493985083770481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (230005663927744345932302542633054401513827993308558416014471493985083770481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (444437238272355594509291550620235629268575935715680372145476014622321 : Int) * 230005663927744345932302542633054401513827993308558416014471493985083770481 = (444437238272355594509291550620235629268575935715680372145476014622321 : Int) * 230005663927744345932302542633054401513827993308558416014471493985083770481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P00LogP2 * (q11EdgeS005G024082P00LogY ^ 2)) = q11EdgeS005G024082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 2 q11EdgeS005G024082P00LogP2 q11EdgeS005G024082P00LogP3 q11EdgeS005G024082P00LogP2_exact hBridge19
theorem q11EdgeS005G024082P00LogP4_exact : (q11EdgeS005G024082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P00LogP4 := by
  have hBridge1 : q11EdgeS005G024082P00LogP4 = N3.frac (33916725795458760281683007665066278007130876405426332495665433580915348097734452943319024961) (1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841) := by simp only [q11EdgeS005G024082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P00LogP3 = N3.frac (444437238272355594509291550620235629268575935715680372145476014622321) (230005663927744345932302542633054401513827993308558416014471493985083770481) := by simp only [q11EdgeS005G024082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge10 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge9.trans hBridge8
  have hInt11 : (230005663927744345932302542633054401513827993308558416014471493985083770481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (444437238272355594509291550620235629268575935715680372145476014622321 : Int) * (76313870384268409893841 : Int) * (1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841 : Int) = (33916725795458760281683007665066278007130876405426332495665433580915348097734452943319024961 : Int) * 230005663927744345932302542633054401513827993308558416014471493985083770481 * 6126975968242134221124561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P00LogP3 * (q11EdgeS005G024082P00LogY ^ 2)) = N3.frac (33916725795458760281683007665066278007130876405426332495665433580915348097734452943319024961) (1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (33916725795458760281683007665066278007130876405426332495665433580915348097734452943319024961 : Int) * 1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841 = (33916725795458760281683007665066278007130876405426332495665433580915348097734452943319024961 : Int) * 1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P00LogP3 * (q11EdgeS005G024082P00LogY ^ 2)) = q11EdgeS005G024082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 3 q11EdgeS005G024082P00LogP3 q11EdgeS005G024082P00LogP4 q11EdgeS005G024082P00LogP3_exact hBridge19
theorem q11EdgeS005G024082P00LogP5_exact : (q11EdgeS005G024082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P00LogP5 := by
  have hBridge1 : q11EdgeS005G024082P00LogP5 = N3.frac (2588316616213412712723877768454246427949689558692151963911672913704642378426854731034115835442139124503977639165201) (8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801) := by simp only [q11EdgeS005G024082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P00LogP4 = N3.frac (33916725795458760281683007665066278007130876405426332495665433580915348097734452943319024961) (1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841) := by simp only [q11EdgeS005G024082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge10 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge9.trans hBridge8
  have hInt11 : (1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (33916725795458760281683007665066278007130876405426332495665433580915348097734452943319024961 : Int) * (76313870384268409893841 : Int) * (8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801 : Int) = (2588316616213412712723877768454246427949689558692151963911672913704642378426854731034115835442139124503977639165201 : Int) * 1409239175444866338264478146611996118882294388061290074839538117236830136983877828755435749835883841 * 6126975968242134221124561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P00LogP4 * (q11EdgeS005G024082P00LogY ^ 2)) = N3.frac (2588316616213412712723877768454246427949689558692151963911672913704642378426854731034115835442139124503977639165201) (8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2588316616213412712723877768454246427949689558692151963911672913704642378426854731034115835442139124503977639165201 : Int) * 8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801 = (2588316616213412712723877768454246427949689558692151963911672913704642378426854731034115835442139124503977639165201 : Int) * 8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P00LogP4 * (q11EdgeS005G024082P00LogY ^ 2)) = q11EdgeS005G024082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 4 q11EdgeS005G024082P00LogP4 q11EdgeS005G024082P00LogP5 q11EdgeS005G024082P00LogP4_exact hBridge19
theorem q11EdgeS005G024082P00LogP6_exact : (q11EdgeS005G024082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P00LogP6 := by
  have hBridge1 : q11EdgeS005G024082P00LogP6 = N3.frac (197524458763158580429292574049299061798724268117462675161723919008493067516208647983757119974913674118632109435393536397217753404271427041) (52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361) := by simp only [q11EdgeS005G024082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P00LogP5 = N3.frac (2588316616213412712723877768454246427949689558692151963911672913704642378426854731034115835442139124503977639165201) (8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801) := by simp only [q11EdgeS005G024082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge10 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge9.trans hBridge8
  have hInt11 : (8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2588316616213412712723877768454246427949689558692151963911672913704642378426854731034115835442139124503977639165201 : Int) * (76313870384268409893841 : Int) * (52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361 : Int) = (197524458763158580429292574049299061798724268117462675161723919008493067516208647983757119974913674118632109435393536397217753404271427041 : Int) * 8634374561456056793643177712550260744863069868273514990528761144327630428827401705381625534930237878876201532122330388118801 * 6126975968242134221124561 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P00LogP5 * (q11EdgeS005G024082P00LogY ^ 2)) = N3.frac (197524458763158580429292574049299061798724268117462675161723919008493067516208647983757119974913674118632109435393536397217753404271427041) (52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (197524458763158580429292574049299061798724268117462675161723919008493067516208647983757119974913674118632109435393536397217753404271427041 : Int) * 52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361 = (197524458763158580429292574049299061798724268117462675161723919008493067516208647983757119974913674118632109435393536397217753404271427041 : Int) * 52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P00LogP5 * (q11EdgeS005G024082P00LogY ^ 2)) = q11EdgeS005G024082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00LogY ^ 2) 5 q11EdgeS005G024082P00LogP5 q11EdgeS005G024082P00LogP6 q11EdgeS005G024082P00LogP5_exact hBridge19
def q11EdgeS005G024082P00LogPositive : QI := ⟨((-8057462601 : Rat) / 17179869184), ((-515677606461 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P00LogPositive_exact : logPos q11EdgeS005G024082P00LogArgument q11EdgeS005G024082P00LogK = q11EdgeS005G024082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082P00LogArgument q11EdgeS005G024082P00LogK q11EdgeS005G024082P00LogDown q11EdgeS005G024082P00LogUp q11EdgeS005G024082P00LogY q11EdgeS005G024082P00LogH0 q11EdgeS005G024082P00LogP6 q11EdgeS005G024082P00LogPositive
    q11EdgeS005G024082P00LogDown_exact q11EdgeS005G024082P00LogUp_exact q11EdgeS005G024082P00LogY_exact q11EdgeS005G024082P00LogH0_exact q11EdgeS005G024082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P00LogDown = N3.frac (1375761280055) (1099511627776) := by simp only [q11EdgeS005G024082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P00LogUp = N3.frac (171970160007) (137438953472) := by simp only [q11EdgeS005G024082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P00LogY = N3.frac (276249652279) (2475272907831) := by simp only [q11EdgeS005G024082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082P00LogH0 = N3.frac (1112713272849755461273038010783758814917800482300586736290422799079945297367210611543287214656106962075022530385686198357163844) (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795) := by simp only [q11EdgeS005G024082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P00LogP6 = N3.frac (197524458763158580429292574049299061798724268117462675161723919008493067516208647983757119974913674118632109435393536397217753404271427041) (52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361) := by simp only [q11EdgeS005G024082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1375761280055 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2475272907831 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2475272907831 ≤ (276249652279 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G024082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (276249652279 : Int) * (1112713272849755461273038010783758814917800482300586736290422799079945297367210611543287214656106962075022530385686198357163844 : Int) * (2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645 : Int) = (307386654710972997586858001156963224881643501203035579857908768603728769520033185614992036605375980837056014330136524054975932953631000476 : Int) * 2475272907831 * 1108078068720193955184207806443950128924093966428434423784524346855379238366183218857308610316047194455779196622365733141912795 := by decide +kernel
  have hBridge21 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0) = N3.frac (307386654710972997586858001156963224881643501203035579857908768603728769520033185614992036605375980837056014330136524054975932953631000476) (2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (307386654710972997586858001156963224881643501203035579857908768603728769520033185614992036605375980837056014330136524054975932953631000476 : Int) * (2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645 : Int) = (614773309421945995173716002313926449763287002406071159715817537207457539040066371229984073210751961674112028660273048109951865907262000952 : Int) * 1 * 2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0)) = N3.frac (614773309421945995173716002313926449763287002406071159715817537207457539040066371229984073210751961674112028660273048109951865907262000952) (2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (130948385996439692942971743065250016207760979209514571816232767357390468792878830169784085166799554151849659137919580036831223665097850799486394067071125889627991 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (276249652279 : Int) * (197524458763158580429292574049299061798724268117462675161723919008493067516208647983757119974913674118632109435393536397217753404271427041 : Int) * (130948385996439692942971743065250016207760979209514571816232767357390468792878830169784085166799554151849659137919580036831223665097850799486394067071125889627991 : Int) = (54566063049920232259327328127075724825578511353247829941187362716293368349134709201925618833060387678314442026651739445255534800975550233411367876439 : Int) * 2475272907831 * 52902605438842476622030770279158736053575715701474024200721336157133092414323117048314048750524533430835863730841125098010151940248831131063486971361 := by decide +kernel
  have hBridge31 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) = N3.frac (54566063049920232259327328127075724825578511353247829941187362716293368349134709201925618833060387678314442026651739445255534800975550233411367876439) (130948385996439692942971743065250016207760979209514571816232767357390468792878830169784085166799554151849659137919580036831223665097850799486394067071125889627991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2475272907831 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (276249652279 : Int) * (276249652279 : Int) * (6126975968242134221124561 : Int) = (76313870384268409893841 : Int) * 2475272907831 * 2475272907831 := by decide +kernel
  have hBridge36 : (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) = N3.frac (76313870384268409893841) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G024082P00LogY ^ 2) = (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogY) := pow_two q11EdgeS005G024082P00LogY
  have hBridge38 : (q11EdgeS005G024082P00LogY ^ 2) = N3.frac (76313870384268409893841) (6126975968242134221124561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6126975968242134221124561 - (76313870384268409893841 : Int) * 1) * (6126975968242134221124561 : Int) = (6050662097857865811230720 : Int) * 1 * 6126975968242134221124561 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2)) = N3.frac (6050662097857865811230720) (6126975968242134221124561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (130948385996439692942971743065250016207760979209514571816232767357390468792878830169784085166799554151849659137919580036831223665097850799486394067071125889627991 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6126975968242134221124561 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (129317372882016045318669237335720751893049401163495935794578477520941753000358573362333236238925379698938475089688837191453964689766211899620427245838548672184320 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6050662097857865811230720 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (54566063049920232259327328127075724825578511353247829941187362716293368349134709201925618833060387678314442026651739445255534800975550233411367876439 : Int) * 6126975968242134221124561 * (129317372882016045318669237335720751893049401163495935794578477520941753000358573362333236238925379698938475089688837191453964689766211899620427245838548672184320 : Int) = (54566063049920232259327328127075724825578511353247829941187362716293368349134709201925618833060387678314442026651739445255534800975550233411367876439 : Int) * 130948385996439692942971743065250016207760979209514571816232767357390468792878830169784085166799554151849659137919580036831223665097850799486394067071125889627991 * (6050662097857865811230720 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2))) = N3.frac (54566063049920232259327328127075724825578511353247829941187362716293368349134709201925618833060387678314442026651739445255534800975550233411367876439) (129317372882016045318669237335720751893049401163495935794578477520941753000358573362333236238925379698938475089688837191453964689766211899620427245838548672184320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (129317372882016045318669237335720751893049401163495935794578477520941753000358573362333236238925379698938475089688837191453964689766211899620427245838548672184320 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (64658686441008022659334618667860375946524700581747967897289238760470876500179286681166618119462689849469237544844418595726982344883105949810213622919274336092160 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (54566063049920232259327328127075724825578511353247829941187362716293368349134709201925618833060387678314442026651739445255534800975550233411367876439 : Int) * (64658686441008022659334618667860375946524700581747967897289238760470876500179286681166618119462689849469237544844418595726982344883105949810213622919274336092160 : Int) = (54566063049920232259327328127075724825578511353247829941187362716293368349134709201925618833060387678314442026651739445255534800975550233411367876439 : Int) * 1 * 129317372882016045318669237335720751893049401163495935794578477520941753000358573362333236238925379698938475089688837191453964689766211899620427245838548672184320 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2)))) = N3.frac (54566063049920232259327328127075724825578511353247829941187362716293368349134709201925618833060387678314442026651739445255534800975550233411367876439) (64658686441008022659334618667860375946524700581747967897289238760470876500179286681166618119462689849469237544844418595726982344883105949810213622919274336092160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS005G024082P00LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS005G024082P00LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS005G024082P00LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (q11EdgeS005G024082P00LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((171970160007 : Int) * 1099511627776 - (1375761280055 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G024082P00LogUp - q11EdgeS005G024082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1375761280055 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1375761280055 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1375761280055 : Int) = (1 : Int) * 1099511627776 * (1375761280055 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G024082P00LogUp - q11EdgeS005G024082P00LogDown) / q11EdgeS005G024082P00LogDown) = N3.frac (1) (1375761280055) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (64658686441008022659334618667860375946524700581747967897289238760470876500179286681166618119462689849469237544844418595726982344883105949810213622919274336092160 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((614773309421945995173716002313926449763287002406071159715817537207457539040066371229984073210751961674112028660273048109951865907262000952 : Int) * 64658686441008022659334618667860375946524700581747967897289238760470876500179286681166618119462689849469237544844418595726982344883105949810213622919274336092160 - (54566063049920232259327328127075724825578511353247829941187362716293368349134709201925618833060387678314442026651739445255534800975550233411367876439 : Int) * 2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645) * (4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320 : Int) = (1115935668624002798181796287958323518447321999408099847109267685403778463949073115415147988635351163856500354800493652255496241869799557366145576056715446953007829 : Int) * 2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645 * 64658686441008022659334618667860375946524700581747967897289238760470876500179286681166618119462689849469237544844418595726982344883105949810213622919274336092160 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2))))) = N3.frac (1115935668624002798181796287958323518447321999408099847109267685403778463949073115415147988635351163856500354800493652255496241869799557366145576056715446953007829) (4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G024082P00LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1115935668624002798181796287958323518447321999408099847109267685403778463949073115415147988635351163856500354800493652255496241869799557366145576056715446953007829 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320) * (474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000 : Int) = (-222687651556363717215256939553509147289785280534789929293489597793263835651856469169928954026266777223699954486823900087174676071286542050653470364733225338282466715567801601851 : Int) * 4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2))))) + ((q11EdgeS005G024082P00LogK : Rat) * L2.hi)) = N3.frac (-222687651556363717215256939553509147289785280534789929293489597793263835651856469169928954026266777223699954486823900087174676071286542050653470364733225338282466715567801601851) (474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (64658686441008022659334618667860375946524700581747967897289238760470876500179286681166618119462689849469237544844418595726982344883105949810213622919274336092160 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (995743771191523548953753127485049789576480388958918705618254276911251498102761014889965919039725423681826258190604046374195528111199831627077289792956824775819264 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((614773309421945995173716002313926449763287002406071159715817537207457539040066371229984073210751961674112028660273048109951865907262000952 : Int) * 64658686441008022659334618667860375946524700581747967897289238760470876500179286681166618119462689849469237544844418595726982344883105949810213622919274336092160 + (54566063049920232259327328127075724825578511353247829941187362716293368349134709201925618833060387678314442026651739445255534800975550233411367876439 : Int) * 2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645) * (995743771191523548953753127485049789576480388958918705618254276911251498102761014889965919039725423681826258190604046374195528111199831627077289792956824775819264 : Int) = (223187133726481194378296800745251985395778332206247787571533570242944263561476458828182946770489541831358330900590815265520121948873781945099162158532159521195887 : Int) * 2742795623264793136159122954306686455339889411758393369722018527817930608174928413717845756923555782942386073566320321884554651861074597645 * 64658686441008022659334618667860375946524700581747967897289238760470876500179286681166618119462689849469237544844418595726982344883105949810213622919274336092160 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2))))) = N3.frac (223187133726481194378296800745251985395778332206247787571533570242944263561476458828182946770489541831358330900590815265520121948873781945099162158532159521195887) (995743771191523548953753127485049789576480388958918705618254276911251498102761014889965919039725423681826258190604046374195528111199831627077289792956824775819264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (995743771191523548953753127485049789576480388958918705618254276911251498102761014889965919039725423681826258190604046374195528111199831627077289792956824775819264 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1375761280055 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((223187133726481194378296800745251985395778332206247787571533570242944263561476458828182946770489541831358330900590815265520121948873781945099162158532159521195887 : Int) * 1375761280055 + (1 : Int) * 995743771191523548953753127485049789576480388958918705618254276911251498102761014889965919039725423681826258190604046374195528111199831627077289792956824775819264) * (4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320 : Int) = (1115935668636024854707955317114192202119742386104076873859027409064769616668361722965339808883710727744201790872035181583487415515496007678960534535063859453404459 : Int) * 995743771191523548953753127485049789576480388958918705618254276911251498102761014889965919039725423681826258190604046374195528111199831627077289792956824775819264 * 1375761280055 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2))))) + ((q11EdgeS005G024082P00LogUp - q11EdgeS005G024082P00LogDown) / q11EdgeS005G024082P00LogDown)) = N3.frac (1115935668636024854707955317114192202119742386104076873859027409064769616668361722965339808883710727744201790872035181583487415515496007678960534535063859453404459) (4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G024082P00LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1115935668636024854707955317114192202119742386104076873859027409064769616668361722965339808883710727744201790872035181583487415515496007678960534535063859453404459 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320) * (474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000 : Int) = (-222687651555217204560843931053235795485320067490298898057065902648058743579619465945103278277549147889998700055410234654587977068386468947255534867553773237668680356833214492869 : Int) * 4978718855957617744768765637425248947882401944794593528091271384556257490513805074449829595198627118409131290953020231870977640555999158135386448964784123879096320 * 1000000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2))))) + ((q11EdgeS005G024082P00LogUp - q11EdgeS005G024082P00LogDown) / q11EdgeS005G024082P00LogDown)) + ((q11EdgeS005G024082P00LogK : Rat) * L2.lo)) = N3.frac (-222687651555217204560843931053235795485320067490298898057065902648058743579619465945103278277549147889998700055410234654587977068386468947255534867553773237668680356833214492869) (474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (-515677606464 : Int) * 474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000 ≤ (-222687651556363717215256939553509147289785280534789929293489597793263835651856469169928954026266777223699954486823900087174676071286542050653470364733225338282466715567801601851 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (-222687651556363717215256939553509147289785280534789929293489597793263835651856469169928954026266777223699954486823900087174676071286542050653470364733225338282466715567801601851 : Int) * 1099511627776 < ((-515677606464 : Int)+1) * 474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2))))) + ((q11EdgeS005G024082P00LogK : Rat) * L2.hi))) = N3.frac (-515677606464) 1099511627776 := root129_rdn_cert (-515677606464 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((-515677606461 : Int)-1) * 474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000 < (-222687651555217204560843931053235795485320067490298898057065902648058743579619465945103278277549147889998700055410234654587977068386468947255534867553773237668680356833214492869 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (-222687651555217204560843931053235795485320067490298898057065902648058743579619465945103278277549147889998700055410234654587977068386468947255534867553773237668680356833214492869 : Int) * 1099511627776 ≤ (-515677606461 : Int) * 474807630153428816296459735624813933170547670821627953347327364402414082576160914845450362701285087433732155890752814471338047080612102330721516510466015232000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2))))) + ((q11EdgeS005G024082P00LogUp - q11EdgeS005G024082P00LogDown) / q11EdgeS005G024082P00LogDown)) + ((q11EdgeS005G024082P00LogK : Rat) * L2.lo))) = N3.frac (-515677606461) 1099511627776 := root129_rup_cert (-515677606461 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G024082P00LogPositive.lo = N3.frac (-8057462601) (17179869184) := by simp only [q11EdgeS005G024082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G024082P00LogPositive.hi = N3.frac (-515677606461) (1099511627776) := by simp only [q11EdgeS005G024082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (-515677606464 : Int) * 17179869184 = (-8057462601 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2))))) + ((q11EdgeS005G024082P00LogK : Rat) * L2.hi))) = q11EdgeS005G024082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (-515677606461 : Int) * 1099511627776 = (-515677606461 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P00LogY * q11EdgeS005G024082P00LogP6) / ((1 : Rat) - (q11EdgeS005G024082P00LogY ^ 2))))) + ((q11EdgeS005G024082P00LogUp - q11EdgeS005G024082P00LogDown) / q11EdgeS005G024082P00LogDown)) + ((q11EdgeS005G024082P00LogK : Rat) * L2.lo))) = q11EdgeS005G024082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G024082P00LogValue : QI := ⟨((-8057462601 : Rat) / 17179869184), ((-515677606461 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P00LogValue_exact : logI q11EdgeS005G024082P00LogArgument = q11EdgeS005G024082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082P00LogArgument q11EdgeS005G024082P00LogK q11EdgeS005G024082P00LogPositive q11EdgeS005G024082P00LogValue q11EdgeS005G024082P00LogK_exact q11EdgeS005G024082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P00LogArgument = N3.frac (822759734740080348912009715747905957831218161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (822759734740080348912009715747905957831218161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P00LogPositive.lo = N3.frac (-8057462601) (17179869184) := by simp only [q11EdgeS005G024082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082P00LogPositive.hi = N3.frac (-515677606461) (1099511627776) := by simp only [q11EdgeS005G024082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082P00LogValue.lo = N3.frac (-8057462601) (17179869184) := by simp only [q11EdgeS005G024082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082P00LogValue.hi = N3.frac (-515677606461) (1099511627776) := by simp only [q11EdgeS005G024082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-8057462601 : Int) * 17179869184 = (-8057462601 : Int) * 17179869184 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P00LogPositive.lo = q11EdgeS005G024082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-515677606461 : Int) * 1099511627776 = (-515677606461 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082P00LogPositive.hi = q11EdgeS005G024082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082P00AtanMagnitude : Rat := ((1729992438486110641881 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082P00AtanReduced : Rat := ((1729992438486110641881 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082P00AtanRatio : Rat := ((1729992438486110641881 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082P00AtanDown : Rat := ((66435292657 : Rat) / 1099511627776)
def q11EdgeS005G024082P00AtanUp : Rat := ((33217646329 : Rat) / 549755813888)
def q11EdgeS005G024082P00AtanIndex : Nat := 0
theorem q11EdgeS005G024082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082P00AtanArgument = q11EdgeS005G024082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082P00AtanArgument = N3.frac (-1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1729992438486110641881 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P00AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G024082P00AtanArgument) = N3.frac (1729992438486110641881) (28631571051950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1729992438486110641881) (28631571051950000000000))
  have hBridge8 : q11EdgeS005G024082P00AtanMagnitude = N3.frac (1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1729992438486110641881 : Int) * 28631571051950000000000 = (1729992438486110641881 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G024082P00AtanArgument) = q11EdgeS005G024082P00AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G024082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082P00AtanMagnitude = q11EdgeS005G024082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G024082P00AtanMagnitude = N3.frac (1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1729992438486110641881 : Int) * 1 ≤ (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082P00AtanReduced = N3.frac (1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1729992438486110641881 : Int) * 28631571051950000000000 = (1729992438486110641881 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082P00AtanMagnitude = q11EdgeS005G024082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082P00AtanIndex_exact : atIdx q11EdgeS005G024082P00AtanReduced = q11EdgeS005G024082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G024082P00AtanReduced = N3.frac (1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (1729992438486110641881 : Int) * 8 < (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G024082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G024082P00AtanIndex]
theorem q11EdgeS005G024082P00AtanRatio_exact : (q11EdgeS005G024082P00AtanReduced - (q11EdgeS005G024082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082P00AtanReduced * ((q11EdgeS005G024082P00AtanIndex : Rat) / 4)) = q11EdgeS005G024082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G024082P00AtanReduced = N3.frac (1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G024082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G024082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G024082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1729992438486110641881 : Int) * 1 - (0 : Int) * 28631571051950000000000) * (28631571051950000000000 : Int) = (1729992438486110641881 : Int) * 28631571051950000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P00AtanReduced - ((q11EdgeS005G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1729992438486110641881) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1729992438486110641881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 28631571051950000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P00AtanReduced * ((q11EdgeS005G024082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082P00AtanReduced * ((q11EdgeS005G024082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1729992438486110641881 : Int) * 1 * (28631571051950000000000 : Int) = (1729992438486110641881 : Int) * 28631571051950000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082P00AtanReduced - ((q11EdgeS005G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P00AtanReduced * ((q11EdgeS005G024082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1729992438486110641881) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082P00AtanRatio = N3.frac (1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1729992438486110641881 : Int) * 28631571051950000000000 = (1729992438486110641881 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082P00AtanReduced - ((q11EdgeS005G024082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P00AtanReduced * ((q11EdgeS005G024082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082P00AtanDown_exact : rdn q11EdgeS005G024082P00AtanRatio = q11EdgeS005G024082P00AtanDown := by
  have hBridge1 : q11EdgeS005G024082P00AtanRatio = N3.frac (1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (28631571051950000000000 : Nat) := by decide +kernel
  have hInt3 : (66435292657 : Int) * 28631571051950000000000 ≤ (1729992438486110641881 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1729992438486110641881 : Int) * 1099511627776 < ((66435292657 : Int)+1) * 28631571051950000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082P00AtanRatio) = N3.frac (66435292657) 1099511627776 := root129_rdn_cert (66435292657 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (66435292657 : Int) * 1099511627776 = (66435292657 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082P00AtanRatio) = q11EdgeS005G024082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082P00AtanUp_exact : rup q11EdgeS005G024082P00AtanRatio = q11EdgeS005G024082P00AtanUp := by
  have hBridge1 : q11EdgeS005G024082P00AtanRatio = N3.frac (1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (28631571051950000000000 : Nat) := by decide +kernel
  have hInt3 : ((66435292658 : Int)-1) * 28631571051950000000000 < (1729992438486110641881 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1729992438486110641881 : Int) * 1099511627776 ≤ (66435292658 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082P00AtanRatio) = N3.frac (66435292658) 1099511627776 := root129_rup_cert (66435292658 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P00AtanUp = N3.frac (33217646329) (549755813888) := by simp only [q11EdgeS005G024082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (66435292658 : Int) * 549755813888 = (33217646329 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082P00AtanRatio) = q11EdgeS005G024082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082P00AtanH0 : Rat := ((8936630860807706300665658793837916075283807778049128312035970607680047987688737625384270728829954764806962070660557590560933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G024082P00AtanH1 : Rat := ((2461674898317847814729068572235373040845611145869371858524492175301761667646944840696345129024858043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G024082P00AtanH2 : Rat := ((1221241031444370666300731983012791187205894917378993597007865735496188298213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G024082P00AtanH3 : Rat := ((144279034820734494568933409174973611663373775975039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G024082P00AtanH4 : Rat := ((13258461182767129778691095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P00AtanP1 : Rat := ((4413648110421238119649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082P00AtanP2 : Rat := ((19480289642624965761474966980225425239883201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082P00AtanP3 : Rat := ((85979143571630096151225929602451076019491308608589934349623116449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082P00AtanP4 : Rat := ((379481684560561516264121466017370725572802674765696968019018937602182358714800122006401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082P00AtanP5 : Rat := ((1674898620000190668043399857272688387681823690093789312903093270457352125162184545105143193212962142381873249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082P00AtanP6 : Rat := ((7392413129310980886940974479053949766713410645005887868943186544928281745429680072425317722944974132933225435378772287511014369601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082P00AtanH6_exact : hsum (-q11EdgeS005G024082P00AtanDown ^ 2) 6 0 = q11EdgeS005G024082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge8 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (-4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082P00AtanH5_exact : hsum (-q11EdgeS005G024082P00AtanDown ^ 2) 5 1 = q11EdgeS005G024082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge8 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (-4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-4413648110421238119649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH6)) = q11EdgeS005G024082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P00AtanDown ^ 2) 5 0 q11EdgeS005G024082P00AtanH6 q11EdgeS005G024082P00AtanH5 q11EdgeS005G024082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5da70f35469b8213 : q11EdgeS005G024082P00AtanH4 = N3.frac (13258461182767129778691095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanH4_exact : hsum (-q11EdgeS005G024082P00AtanDown ^ 2) 4 2 = q11EdgeS005G024082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge8 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (-4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P00AtanH4 = N3.frac (13258461182767129778691095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5da70f35469b8213
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4413648110421238119649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4413648110421238119649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH5) = N3.frac (-4413648110421238119649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4413648110421238119649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13258461182767129778691095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH5)) = N3.frac (13258461182767129778691095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13258461182767129778691095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13258461182767129778691095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH5)) = q11EdgeS005G024082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P00AtanDown ^ 2) 4 1 q11EdgeS005G024082P00AtanH5 q11EdgeS005G024082P00AtanH4 q11EdgeS005G024082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd7e1d5d820a2c7e : q11EdgeS005G024082P00AtanH3 = N3.frac (144279034820734494568933409174973611663373775975039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanH3_exact : hsum (-q11EdgeS005G024082P00AtanDown ^ 2) 3 3 = q11EdgeS005G024082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge8 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (-4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P00AtanH3 = N3.frac (144279034820734494568933409174973611663373775975039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd7e1d5d820a2c7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P00AtanH4 = N3.frac (13258461182767129778691095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5da70f35469b8213
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4413648110421238119649 : Int) * (13258461182767129778691095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-58518182146413476175912751991201040366220825655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH4) = N3.frac (-58518182146413476175912751991201040366220825655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-58518182146413476175912751991201040366220825655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144279034820734494568933409174973611663373775975039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH4)) = N3.frac (144279034820734494568933409174973611663373775975039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144279034820734494568933409174973611663373775975039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144279034820734494568933409174973611663373775975039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH4)) = q11EdgeS005G024082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P00AtanDown ^ 2) 3 2 q11EdgeS005G024082P00AtanH4 q11EdgeS005G024082P00AtanH3 q11EdgeS005G024082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8b2d7e791e341e98 : q11EdgeS005G024082P00AtanH2 = N3.frac (1221241031444370666300731983012791187205894917378993597007865735496188298213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanH2_exact : hsum (-q11EdgeS005G024082P00AtanDown ^ 2) 2 4 = q11EdgeS005G024082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge8 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (-4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P00AtanH2 = N3.frac (1221241031444370666300731983012791187205894917378993597007865735496188298213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b2d7e791e341e98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P00AtanH3 = N3.frac (144279034820734494568933409174973611663373775975039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd7e1d5d820a2c7e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4413648110421238119649 : Int) * (144279034820734494568933409174973611663373775975039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-636796889409934820098637000410268852510284631162068194081472399919441311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH3) = N3.frac (-636796889409934820098637000410268852510284631162068194081472399919441311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-636796889409934820098637000410268852510284631162068194081472399919441311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221241031444370666300731983012791187205894917378993597007865735496188298213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH3)) = N3.frac (1221241031444370666300731983012791187205894917378993597007865735496188298213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221241031444370666300731983012791187205894917378993597007865735496188298213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221241031444370666300731983012791187205894917378993597007865735496188298213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH3)) = q11EdgeS005G024082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P00AtanDown ^ 2) 2 3 q11EdgeS005G024082P00AtanH3 q11EdgeS005G024082P00AtanH2 q11EdgeS005G024082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec9b18d0cbed1aef : q11EdgeS005G024082P00AtanH1 = N3.frac (2461674898317847814729068572235373040845611145869371858524492175301761667646944840696345129024858043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanH1_exact : hsum (-q11EdgeS005G024082P00AtanDown ^ 2) 1 5 = q11EdgeS005G024082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge8 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (-4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P00AtanH1 = N3.frac (2461674898317847814729068572235373040845611145869371858524492175301761667646944840696345129024858043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec9b18d0cbed1aef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P00AtanH2 = N3.frac (1221241031444370666300731983012791187205894917378993597007865735496188298213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b2d7e791e341e98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4413648110421238119649 : Int) * (1221241031444370666300731983012791187205894917378993597007865735496188298213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-5390128170803330437181498390459651520512577452562090764340881732902115629694994580176081386887237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH2) = N3.frac (-5390128170803330437181498390459651520512577452562090764340881732902115629694994580176081386887237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-5390128170803330437181498390459651520512577452562090764340881732902115629694994580176081386887237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461674898317847814729068572235373040845611145869371858524492175301761667646944840696345129024858043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH2)) = N3.frac (2461674898317847814729068572235373040845611145869371858524492175301761667646944840696345129024858043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461674898317847814729068572235373040845611145869371858524492175301761667646944840696345129024858043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461674898317847814729068572235373040845611145869371858524492175301761667646944840696345129024858043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH2)) = q11EdgeS005G024082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P00AtanDown ^ 2) 1 4 q11EdgeS005G024082P00AtanH2 q11EdgeS005G024082P00AtanH1 q11EdgeS005G024082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_990fad1fd2a0ed25 : q11EdgeS005G024082P00AtanH0 = N3.frac (8936630860807706300665658793837916075283807778049128312035970607680047987688737625384270728829954764806962070660557590560933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanH0_exact : hsum (-q11EdgeS005G024082P00AtanDown ^ 2) 0 6 = q11EdgeS005G024082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge8 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (-4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P00AtanH0 = N3.frac (8936630860807706300665658793837916075283807778049128312035970607680047987688737625384270728829954764806962070660557590560933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_990fad1fd2a0ed25
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P00AtanH1 = N3.frac (2461674898317847814729068572235373040845611145869371858524492175301761667646944840696345129024858043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec9b18d0cbed1aef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4413648110421238119649 : Int) * (2461674898317847814729068572235373040845611145869371858524492175301761667646944840696345129024858043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-10864966763431962492101137152520069268622794104131159922264062733296022599617114007450420285722821118442420225012473986907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH1) = N3.frac (-10864966763431962492101137152520069268622794104131159922264062733296022599617114007450420285722821118442420225012473986907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-10864966763431962492101137152520069268622794104131159922264062733296022599617114007450420285722821118442420225012473986907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8936630860807706300665658793837916075283807778049128312035970607680047987688737625384270728829954764806962070660557590560933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH1)) = N3.frac (8936630860807706300665658793837916075283807778049128312035970607680047987688737625384270728829954764806962070660557590560933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8936630860807706300665658793837916075283807778049128312035970607680047987688737625384270728829954764806962070660557590560933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8936630860807706300665658793837916075283807778049128312035970607680047987688737625384270728829954764806962070660557590560933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P00AtanDown ^ 2)) * q11EdgeS005G024082P00AtanH1)) = q11EdgeS005G024082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P00AtanDown ^ 2) 0 5 q11EdgeS005G024082P00AtanH1 q11EdgeS005G024082P00AtanH0 q11EdgeS005G024082P00AtanH1_exact hBridge33
theorem q11EdgeS005G024082P00AtanP0_exact : (q11EdgeS005G024082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G024082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3762011a0fb241aa : q11EdgeS005G024082P00AtanP1 = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanP1_exact : (q11EdgeS005G024082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G024082P00AtanP1 = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3762011a0fb241aa
  have hBridge2 : q11EdgeS005G024082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge10 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4413648110421238119649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P00AtanP0 * (q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4413648110421238119649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4413648110421238119649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P00AtanP0 * (q11EdgeS005G024082P00AtanDown ^ 2)) = q11EdgeS005G024082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00AtanDown ^ 2) 0 q11EdgeS005G024082P00AtanP0 q11EdgeS005G024082P00AtanP1 q11EdgeS005G024082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d08743677acf8ed3 : q11EdgeS005G024082P00AtanP2 = N3.frac (19480289642624965761474966980225425239883201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanP2_exact : (q11EdgeS005G024082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G024082P00AtanP2 = N3.frac (19480289642624965761474966980225425239883201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d08743677acf8ed3
  have hBridge2 : q11EdgeS005G024082P00AtanP1 = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3762011a0fb241aa
  have hBridge3 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge10 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4413648110421238119649 : Int) * (4413648110421238119649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (19480289642624965761474966980225425239883201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P00AtanP1 * (q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (19480289642624965761474966980225425239883201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19480289642624965761474966980225425239883201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (19480289642624965761474966980225425239883201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P00AtanP1 * (q11EdgeS005G024082P00AtanDown ^ 2)) = q11EdgeS005G024082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00AtanDown ^ 2) 1 q11EdgeS005G024082P00AtanP1 q11EdgeS005G024082P00AtanP2 q11EdgeS005G024082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5c0a818e0e6cf76c : q11EdgeS005G024082P00AtanP3 = N3.frac (85979143571630096151225929602451076019491308608589934349623116449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanP3_exact : (q11EdgeS005G024082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G024082P00AtanP3 = N3.frac (85979143571630096151225929602451076019491308608589934349623116449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c0a818e0e6cf76c
  have hBridge2 : q11EdgeS005G024082P00AtanP2 = N3.frac (19480289642624965761474966980225425239883201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d08743677acf8ed3
  have hBridge3 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge10 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19480289642624965761474966980225425239883201 : Int) * (4413648110421238119649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (85979143571630096151225929602451076019491308608589934349623116449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P00AtanP2 * (q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (85979143571630096151225929602451076019491308608589934349623116449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85979143571630096151225929602451076019491308608589934349623116449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (85979143571630096151225929602451076019491308608589934349623116449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P00AtanP2 * (q11EdgeS005G024082P00AtanDown ^ 2)) = q11EdgeS005G024082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00AtanDown ^ 2) 2 q11EdgeS005G024082P00AtanP2 q11EdgeS005G024082P00AtanP3 q11EdgeS005G024082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9aa0a5fa478865ab : q11EdgeS005G024082P00AtanP4 = N3.frac (379481684560561516264121466017370725572802674765696968019018937602182358714800122006401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanP4_exact : (q11EdgeS005G024082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G024082P00AtanP4 = N3.frac (379481684560561516264121466017370725572802674765696968019018937602182358714800122006401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9aa0a5fa478865ab
  have hBridge2 : q11EdgeS005G024082P00AtanP3 = N3.frac (85979143571630096151225929602451076019491308608589934349623116449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c0a818e0e6cf76c
  have hBridge3 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge10 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85979143571630096151225929602451076019491308608589934349623116449 : Int) * (4413648110421238119649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (379481684560561516264121466017370725572802674765696968019018937602182358714800122006401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P00AtanP3 * (q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (379481684560561516264121466017370725572802674765696968019018937602182358714800122006401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379481684560561516264121466017370725572802674765696968019018937602182358714800122006401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (379481684560561516264121466017370725572802674765696968019018937602182358714800122006401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P00AtanP3 * (q11EdgeS005G024082P00AtanDown ^ 2)) = q11EdgeS005G024082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00AtanDown ^ 2) 3 q11EdgeS005G024082P00AtanP3 q11EdgeS005G024082P00AtanP4 q11EdgeS005G024082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dea17dcdbdebbc7c : q11EdgeS005G024082P00AtanP5 = N3.frac (1674898620000190668043399857272688387681823690093789312903093270457352125162184545105143193212962142381873249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanP5_exact : (q11EdgeS005G024082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G024082P00AtanP5 = N3.frac (1674898620000190668043399857272688387681823690093789312903093270457352125162184545105143193212962142381873249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dea17dcdbdebbc7c
  have hBridge2 : q11EdgeS005G024082P00AtanP4 = N3.frac (379481684560561516264121466017370725572802674765696968019018937602182358714800122006401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9aa0a5fa478865ab
  have hBridge3 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge10 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379481684560561516264121466017370725572802674765696968019018937602182358714800122006401 : Int) * (4413648110421238119649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1674898620000190668043399857272688387681823690093789312903093270457352125162184545105143193212962142381873249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P00AtanP4 * (q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (1674898620000190668043399857272688387681823690093789312903093270457352125162184545105143193212962142381873249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1674898620000190668043399857272688387681823690093789312903093270457352125162184545105143193212962142381873249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1674898620000190668043399857272688387681823690093789312903093270457352125162184545105143193212962142381873249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P00AtanP4 * (q11EdgeS005G024082P00AtanDown ^ 2)) = q11EdgeS005G024082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00AtanDown ^ 2) 4 q11EdgeS005G024082P00AtanP4 q11EdgeS005G024082P00AtanP5 q11EdgeS005G024082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f560cb7876427652 : q11EdgeS005G024082P00AtanP6 = N3.frac (7392413129310980886940974479053949766713410645005887868943186544928281745429680072425317722944974132933225435378772287511014369601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanP6_exact : (q11EdgeS005G024082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G024082P00AtanP6 = N3.frac (7392413129310980886940974479053949766713410645005887868943186544928281745429680072425317722944974132933225435378772287511014369601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f560cb7876427652
  have hBridge2 : q11EdgeS005G024082P00AtanP5 = N3.frac (1674898620000190668043399857272688387681823690093789312903093270457352125162184545105143193212962142381873249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dea17dcdbdebbc7c
  have hBridge3 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (66435292657 : Int) * (66435292657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4413648110421238119649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P00AtanDown ^ 2) = (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanDown) := pow_two q11EdgeS005G024082P00AtanDown
  have hBridge10 : (q11EdgeS005G024082P00AtanDown ^ 2) = N3.frac (4413648110421238119649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1674898620000190668043399857272688387681823690093789312903093270457352125162184545105143193212962142381873249 : Int) * (4413648110421238119649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7392413129310980886940974479053949766713410645005887868943186544928281745429680072425317722944974132933225435378772287511014369601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P00AtanP5 * (q11EdgeS005G024082P00AtanDown ^ 2)) = N3.frac (7392413129310980886940974479053949766713410645005887868943186544928281745429680072425317722944974132933225435378772287511014369601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7392413129310980886940974479053949766713410645005887868943186544928281745429680072425317722944974132933225435378772287511014369601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7392413129310980886940974479053949766713410645005887868943186544928281745429680072425317722944974132933225435378772287511014369601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P00AtanP5 * (q11EdgeS005G024082P00AtanDown ^ 2)) = q11EdgeS005G024082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P00AtanDown ^ 2) 5 q11EdgeS005G024082P00AtanP5 q11EdgeS005G024082P00AtanP6 q11EdgeS005G024082P00AtanP5_exact hBridge19
def q11EdgeS005G024082P00AtanSeries : QI := ⟨((9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Rat) / (45045 * 2 ^ 520)), ((9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G024082P00AtanShifted : QI := ⟨((9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Rat) / (45045 * 2 ^ 520)), ((9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G024082P00AtanPositive : QI := ⟨((9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Rat) / (45045 * 2 ^ 520)), ((9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G024082P00AtanValue : QI := ⟨((-66354620115 : Rat) / 1099511627776), ((-66354620113 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5a54edcdfd5c5b72 : q11EdgeS005G024082P00AtanSeries.lo = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_db4e420731d1dd43 : q11EdgeS005G024082P00AtanSeries.hi = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanSeries_exact : atser q11EdgeS005G024082P00AtanRatio = q11EdgeS005G024082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082P00AtanRatio q11EdgeS005G024082P00AtanDown q11EdgeS005G024082P00AtanUp q11EdgeS005G024082P00AtanH0 q11EdgeS005G024082P00AtanP6 q11EdgeS005G024082P00AtanSeries
    q11EdgeS005G024082P00AtanDown_exact q11EdgeS005G024082P00AtanUp_exact q11EdgeS005G024082P00AtanH0_exact q11EdgeS005G024082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P00AtanDown = N3.frac (66435292657) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P00AtanUp = N3.frac (33217646329) (549755813888) := by simp only [q11EdgeS005G024082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P00AtanH0 = N3.frac (8936630860807706300665658793837916075283807778049128312035970607680047987688737625384270728829954764806962070660557590560933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_990fad1fd2a0ed25
  have hBridge7 : q11EdgeS005G024082P00AtanP6 = N3.frac (7392413129310980886940974479053949766713410645005887868943186544928281745429680072425317722944974132933225435378772287511014369601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f560cb7876427652
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (66435292657 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G024082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (66435292657 : Int) * (8936630860807706300665658793837916075283807778049128312035970607680047987688737625384270728829954764806962070660557590560933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (593707686605337799485625875878327582684484614068026739933854122832274119881905217165291257954336731988022129275432856835718364645968981 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanH0) = N3.frac (593707686605337799485625875878327582684484614068026739933854122832274119881905217165291257954336731988022129275432856835718364645968981) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (66435292657 : Int) * (7392413129310980886940974479053949766713410645005887868943186544928281745429680072425317722944974132933225435378772287511014369601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (491117129687224199987657069000717269243382313247585296061366659418455076833771567825456938700058200428713653638344978566155585755374799319857 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanP6) = N3.frac (491117129687224199987657069000717269243382313247585296061366659418455076833771567825456938700058200428713653638344978566155585755374799319857) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (491117129687224199987657069000717269243382313247585296061366659418455076833771567825456938700058200428713653638344978566155585755374799319857 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (491117129687224199987657069000717269243382313247585296061366659418455076833771567825456938700058200428713653638344978566155585755374799319857 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanP6) / (13 : Rat)) = N3.frac (491117129687224199987657069000717269243382313247585296061366659418455076833771567825456938700058200428713653638344978566155585755374799319857) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((593707686605337799485625875878327582684484614068026739933854122832274119881905217165291257954336731988022129275432856835718364645968981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (491117129687224199987657069000717269243382313247585296061366659418455076833771567825456938700058200428713653638344978566155585755374799319857 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanH0) - ((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanP6) / (13 : Rat))) = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((593707686605337799485625875878327582684484614068026739933854122832274119881905217165291257954336731988022129275432856835718364645968981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (491117129687224199987657069000717269243382313247585296061366659418455076833771567825456938700058200428713653638344978566155585755374799319857 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9330731171331225829567861710446752158542340723224943275941167822807273051056567882759188000872443411150084807217858043240509694377820540462808947594164949951033 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanH0) + ((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanP6) / (13 : Rat))) = N3.frac (9330731171331225829567861710446752158542340723224943275941167822807273051056567882759188000872443411150084807217858043240509694377820540462808947594164949951033) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((33217646329 : Int) * 1099511627776 - (66435292657 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G024082P00AtanUp - q11EdgeS005G024082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9330731171331225829567861710446752158542340723224943275941167822807273051056567882759188000872443411150084807217858043240509694377820540462808947594164949951033 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanH0) + ((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P00AtanUp - q11EdgeS005G024082P00AtanDown)) = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G024082P00AtanSeries.lo = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a54edcdfd5c5b72
  have hBridge52 : q11EdgeS005G024082P00AtanSeries.hi = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db4e420731d1dd43
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanH0) - ((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanP6) / (13 : Rat))) = q11EdgeS005G024082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanH0) + ((q11EdgeS005G024082P00AtanDown * q11EdgeS005G024082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P00AtanUp - q11EdgeS005G024082P00AtanDown)) = q11EdgeS005G024082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d7015ccdfb16a5df : q11EdgeS005G024082P00AtanShifted.lo = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d29796a4af2ba36 : q11EdgeS005G024082P00AtanShifted.hi = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanShifted_exact : atanS q11EdgeS005G024082P00AtanReduced = q11EdgeS005G024082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082P00AtanReduced q11EdgeS005G024082P00AtanRatio q11EdgeS005G024082P00AtanIndex q11EdgeS005G024082P00AtanSeries q11EdgeS005G024082P00AtanShifted
    q11EdgeS005G024082P00AtanIndex_exact q11EdgeS005G024082P00AtanRatio_exact q11EdgeS005G024082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P00AtanSeries.lo = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a54edcdfd5c5b72
  have hBridge5 : q11EdgeS005G024082P00AtanSeries.hi = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db4e420731d1dd43
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G024082P00AtanSeries.lo) = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G024082P00AtanSeries.hi) = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G024082P00AtanShifted.lo = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7015ccdfb16a5df
  have hBridge17 : q11EdgeS005G024082P00AtanShifted.hi = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d29796a4af2ba36
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G024082P00AtanSeries.lo) = q11EdgeS005G024082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G024082P00AtanSeries.hi) = q11EdgeS005G024082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G024082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e7b340ccd773c444 : q11EdgeS005G024082P00AtanPositive.lo = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3c687b1a79e888c : q11EdgeS005G024082P00AtanPositive.hi = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P00AtanPositive_exact : atanP q11EdgeS005G024082P00AtanMagnitude = q11EdgeS005G024082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082P00AtanMagnitude q11EdgeS005G024082P00AtanReduced q11EdgeS005G024082P00AtanShifted q11EdgeS005G024082P00AtanPositive
    q11EdgeS005G024082P00AtanReduced_exact q11EdgeS005G024082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P00AtanMagnitude = N3.frac (1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1729992438486110641881 : Int) * 1 ≤ (1 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P00AtanShifted.lo = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7015ccdfb16a5df
  have hBridge10 : q11EdgeS005G024082P00AtanShifted.hi = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5d29796a4af2ba36
  have hBridge11 : q11EdgeS005G024082P00AtanPositive.lo = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7b340ccd773c444
  have hBridge12 : q11EdgeS005G024082P00AtanPositive.hi = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3c687b1a79e888c
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G024082P00AtanShifted.lo = q11EdgeS005G024082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G024082P00AtanShifted.hi = q11EdgeS005G024082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G024082P00AtanValue_exact : atanI q11EdgeS005G024082P00AtanArgument = q11EdgeS005G024082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082P00AtanArgument q11EdgeS005G024082P00AtanMagnitude q11EdgeS005G024082P00AtanPositive q11EdgeS005G024082P00AtanValue
    q11EdgeS005G024082P00AtanMagnitude_exact q11EdgeS005G024082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P00AtanArgument = N3.frac (-1729992438486110641881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1729992438486110641881 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P00AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P00AtanPositive.lo = N3.frac (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7b340ccd773c444
  have hBridge10 : q11EdgeS005G024082P00AtanPositive.hi = N3.frac (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3c687b1a79e888c
  have hBridge11 : (-q11EdgeS005G024082P00AtanPositive.hi) = N3.frac (-9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-66354620115 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) ≤ (-9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 81993757196244354479248184648186128770515023483819839505985158530642929376249484399535123328535631766673809286139349449212663855018916536968443397509899744182272 rfl
  have hInt14 : (-9330731171471844993016845580509336205758373899467388879277511448297723776302892752734324343230762599562579803058752447352873455706145994527282488405786790928953 : Int) * 1099511627776 < ((-66354620115 : Int)+1) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 72618648104047302826431676099124549965435833063657756577101644728863466971824224034395226178261978447802346887175278175928416119704701573300255154676739130523647 rfl
  have hBridge15 : (rdn (-q11EdgeS005G024082P00AtanPositive.hi)) = N3.frac (-66354620115) 1099511627776 := root129_rdn_cert (-66354620115 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G024082P00AtanPositive.lo) = N3.frac (-9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-66354620113 : Int)-1) * ((45045 * 2 ^ 520 : Nat) : Int) < (-9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 81997499319977563641291169501294633751450335684303621859990931215074309997584922294615357500664566953924567919757155981371367648259989359614141534492604112044031 rfl
  have hInt19 : (-9330731171331222426126152977983046244078852548254267419301737017041171345785618112865505542835478380733499615814529072254889980647119077004599662846805663342023 : Int) * 1099511627776 ≤ (-66354620113 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 72614905980314093664388691246016044984500520863173974223095872044432086350488786139314992006133043260551588253557471643769712326463628750654557017694034762661888 rfl
  have hBridge20 : (rup (-q11EdgeS005G024082P00AtanPositive.lo)) = N3.frac (-66354620113) 1099511627776 := root129_rup_cert (-66354620113 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P00AtanValue.lo = N3.frac (-66354620115) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G024082P00AtanValue.hi = N3.frac (-66354620113) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-66354620115 : Int) * 1099511627776 = (-66354620115 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G024082P00AtanPositive.hi)) = q11EdgeS005G024082P00AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-66354620113 : Int) * 1099511627776 = (-66354620113 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G024082P00AtanPositive.lo)) = q11EdgeS005G024082P00AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G024082P00 : EV := ⟨⟨((6181952453 : Rat) / 549755813888), ((12363904909 : Rat) / 1099511627776)⟩, ⟨((-8057462601 : Rat) / 34359738368), ((-515677606461 : Rat) / 2199023255552)⟩, ⟨((-66354620115 : Rat) / 1099511627776), ((-66354620113 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G024082P00AtU_exact : edge q11EdgeS005G024082P00U q11EdgeS005G024082Y = q11EdgeS005G024082P00 := by
  refine q11Edge082_exact q11EdgeS005G024082P00U q11EdgeS005G024082Y q11EdgeS005G024082P00LogArgument q11EdgeS005G024082P00AtanArgument q11EdgeS005G024082P00LogValue q11EdgeS005G024082P00AtanValue q11EdgeS005G024082P00
    q11EdgeS005G024082P00LogArgument_exact q11EdgeS005G024082P00AtanArgument_exact q11EdgeS005G024082P00LogValue_exact q11EdgeS005G024082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P00U = N3.frac (-1729992438486110641881) (36264348921754399405000) := by simp only [q11EdgeS005G024082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-1729992438486110641881 : Int) * 1 < (0 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G024082P00U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082P00LogValue.lo = N3.frac (-8057462601) (17179869184) := by simp only [q11EdgeS005G024082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082P00LogValue.hi = N3.frac (-515677606461) (1099511627776) := by simp only [q11EdgeS005G024082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-8057462601 : Int) * (34359738368 : Int) = (-8057462601 : Int) * 2 * 17179869184 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.lo) = N3.frac (-8057462601) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-515677606461 : Int) * (2199023255552 : Int) = (-515677606461 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.hi) = N3.frac (-515677606461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082P00AtanValue.lo = N3.frac (-66354620115) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082P00AtanValue.hi = N3.frac (-66354620113) (1099511627776) := by simp only [q11EdgeS005G024082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-515677606461 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2714700862013 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.hi) - (1 : Rat)) = N3.frac (-2714700862013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1729992438486110641881 : Int) * (-2714700862013 : Int) * (79746146626390020294961591746560000 : Int) = (4696411964034216436242043439766453 : Int) * 36264348921754399405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.hi) - (1 : Rat))) = N3.frac (4696411964034216436242043439766453) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (-66354620115 : Int) * (62301677051867203355438743552 : Int) = (-2968495344449645593709765625 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082P00AtanValue.lo) = N3.frac (-2968495344449645593709765625) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((4696411964034216436242043439766453 : Int) * 62301677051867203355438743552 + (-2968495344449645593709765625 : Int) * 79746146626390020294961591746560000) * (79746146626390020294961591746560000 : Int) = (896737923138670076293543439766453 : Int) * 79746146626390020294961591746560000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P00AtanValue.lo)) = N3.frac (896737923138670076293543439766453) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-8057462601 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-42417200969 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.lo) - (1 : Rat)) = N3.frac (-42417200969) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1246033541037344067108774871040000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1729992438486110641881 : Int) * (-42417200969 : Int) * (1246033541037344067108774871040000 : Int) = (73381436938115725211835965182689 : Int) * 36264348921754399405000 * 34359738368 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.lo) - (1 : Rat))) = N3.frac (73381436938115725211835965182689) (1246033541037344067108774871040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (-66354620113 : Int) * (62301677051867203355438743552 : Int) = (-2968495344360171934172421875 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082P00AtanValue.hi) = N3.frac (-2968495344360171934172421875) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1246033541037344067108774871040000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1246033541037344067108774871040000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((73381436938115725211835965182689 : Int) * 62301677051867203355438743552 + (-2968495344360171934172421875 : Int) * 1246033541037344067108774871040000) * (1246033541037344067108774871040000 : Int) = (14011530050912286528387527682689 : Int) * 1246033541037344067108774871040000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P00AtanValue.hi)) = N3.frac (14011530050912286528387527682689) (1246033541037344067108774871040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (79746146626390020294961591746560000 : Nat) := by decide +kernel
  have hInt79 : (12363904906 : Int) * 79746146626390020294961591746560000 ≤ (896737923138670076293543439766453 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (896737923138670076293543439766453 : Int) * 1099511627776 < ((12363904906 : Int)+1) * 79746146626390020294961591746560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P00AtanValue.lo))) = N3.frac (12363904906) 1099511627776 := root129_rdn_cert (12363904906 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1246033541037344067108774871040000 : Nat) := by decide +kernel
  have hInt83 : ((12363904909 : Int)-1) * 1246033541037344067108774871040000 < (14011530050912286528387527682689 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (14011530050912286528387527682689 : Int) * 1099511627776 ≤ (12363904909 : Int) * 1246033541037344067108774871040000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P00AtanValue.hi))) = N3.frac (12363904909) 1099511627776 := root129_rup_cert (12363904909 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082P00.g.lo = N3.frac (6181952453) (549755813888) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (12363904906 : Int) * 549755813888 = (6181952453 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P00AtanValue.lo))) = q11EdgeS005G024082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082P00.g.hi = N3.frac (12363904909) (1099511627776) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (12363904909 : Int) * 1099511627776 = (12363904909 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P00AtanValue.hi))) = q11EdgeS005G024082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082P00.l.lo = N3.frac (-8057462601) (34359738368) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-8057462601 : Int) * 34359738368 = (-8057462601 : Int) * 34359738368 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.lo) = q11EdgeS005G024082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082P00.l.hi = N3.frac (-515677606461) (2199023255552) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-515677606461 : Int) * 2199023255552 = (-515677606461 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P00LogValue.hi) = q11EdgeS005G024082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082P00.a.lo = N3.frac (-66354620115) (1099511627776) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-66354620115 : Int) * 1099511627776 = (-66354620115 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082P00AtanValue.lo = q11EdgeS005G024082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082P00.a.hi = N3.frac (-66354620113) (1099511627776) := by simp only [q11EdgeS005G024082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-66354620113 : Int) * 1099511627776 = (-66354620113 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082P00AtanValue.hi = q11EdgeS005G024082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082P00_exact : edge (q11EdgeS005G024082X - pinnedEdge 0) q11EdgeS005G024082Y = q11EdgeS005G024082P00 := by
  rw [q11EdgeS005G024082P00U_exact]
  exact q11EdgeS005G024082P00AtU_exact

end Li2Lean.P0.Q11Data
end
