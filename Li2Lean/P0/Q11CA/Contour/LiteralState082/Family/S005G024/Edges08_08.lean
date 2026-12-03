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

def q11EdgeS005G024082P08U : Rat := ((-37994341360240510046881 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082P08LogArgument : Rat := ((2263336836301343920842272979678970700817828161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082P08AtanArgument : Rat := ((-37994341360240510046881 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082P08U_exact : q11EdgeS005G024082X - pinnedEdge 8 = q11EdgeS005G024082P08U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 32 - (40 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (-37994341360240510046881 : Int) * 36264348921754399405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X - pinnedEdge 8) = N3.frac (-37994341360240510046881) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082P08U = N3.frac (-37994341360240510046881) (36264348921754399405000) := by simp only [q11EdgeS005G024082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-37994341360240510046881 : Int) * 36264348921754399405000 = (-37994341360240510046881 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X - pinnedEdge 8) = q11EdgeS005G024082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082P08LogArgument_exact : q11EdgeS005G024082P08U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082P08LogArgument := by
  have hBridge1 : q11EdgeS005G024082P08U = N3.frac (-37994341360240510046881) (36264348921754399405000) := by simp only [q11EdgeS005G024082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-37994341360240510046881 : Int) * (-37994341360240510046881 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (1443569975398482691243470479678970700817828161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P08U * q11EdgeS005G024082P08U) = N3.frac (1443569975398482691243470479678970700817828161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08U ^ 2) = (q11EdgeS005G024082P08U * q11EdgeS005G024082P08U) := pow_two q11EdgeS005G024082P08U
  have hBridge8 : (q11EdgeS005G024082P08U ^ 2) = N3.frac (1443569975398482691243470479678970700817828161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1443569975398482691243470479678970700817828161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (2263336836301343920842272979678970700817828161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082P08U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (2263336836301343920842272979678970700817828161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082P08LogArgument = N3.frac (2263336836301343920842272979678970700817828161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2263336836301343920842272979678970700817828161 : Int) * 1315103002718749470738998702472264354025000000 = (2263336836301343920842272979678970700817828161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082P08U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082P08AtanArgument_exact : q11EdgeS005G024082P08U / q11EdgeS005G024082Y = q11EdgeS005G024082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G024082P08U = N3.frac (-37994341360240510046881) (36264348921754399405000) := by simp only [q11EdgeS005G024082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-37994341360240510046881 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (-37994341360240510046881 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P08U / q11EdgeS005G024082Y) = N3.frac (-37994341360240510046881) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082P08AtanArgument = N3.frac (-37994341360240510046881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-37994341360240510046881 : Int) * 28631571051950000000000 = (-37994341360240510046881 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P08U / q11EdgeS005G024082Y) = q11EdgeS005G024082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082P08LogK : Int := 1
def q11EdgeS005G024082P08LogDown : Rat := ((473074193417 : Rat) / 549755813888)
def q11EdgeS005G024082P08LogUp : Rat := ((946148386835 : Rat) / 1099511627776)
def q11EdgeS005G024082P08LogY : Rat := ((-76681620471 : Rat) / 1022830007305)
theorem q11EdgeS005G024082P08LogK_exact : logRed q11EdgeS005G024082P08LogArgument = q11EdgeS005G024082P08LogK := by
  have hBridge1 : q11EdgeS005G024082P08LogArgument = N3.frac (2263336836301343920842272979678970700817828161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-495704178812668916593659988589483826062578559 : Int) * 2263336836301343920842272979678970700817828161 + (853123691068906511240154206391651311183758073 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082P08LogArgument.num = (2263336836301343920842272979678970700817828161 : Int) ∧ q11EdgeS005G024082P08LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (-495704178812668916593659988589483826062578559) (853123691068906511240154206391651311183758073) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 2263336836301343920842272979678970700817828161 := by decide +kernel
  have hInt6 : (2263336836301343920842272979678970700817828161 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2263336836301343920842272979678970700817828161 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 149 ≤ 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hInt9 : (1315103002718749470738998702472264354025000000 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 1315103002718749470738998702472264354025000000 = 149 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2630206005437498941477997404944528708050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2263336836301343920842272979678970700817828161 : Int) * 1 * (2630206005437498941477997404944528708050000000 : Int) = (2263336836301343920842272979678970700817828161 : Int) * 1315103002718749470738998702472264354025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P08LogArgument / pow2z (1 : Int)) = N3.frac (2263336836301343920842272979678970700817828161) (2630206005437498941477997404944528708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2630206005437498941477997404944528708050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (2263336836301343920842272979678970700817828161 : Int) * 3 ≤ (4 : Int) * 2630206005437498941477997404944528708050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (2630206005437498941477997404944528708050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 2630206005437498941477997404944528708050000000 ≤ (2263336836301343920842272979678970700817828161 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 149 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2263336836301343920842272979678970700817828161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G024082P08LogDown_exact : rdn (q11EdgeS005G024082P08LogArgument / pow2z q11EdgeS005G024082P08LogK) = q11EdgeS005G024082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G024082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P08LogArgument = N3.frac (2263336836301343920842272979678970700817828161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2630206005437498941477997404944528708050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2263336836301343920842272979678970700817828161 : Int) * 1 * (2630206005437498941477997404944528708050000000 : Int) = (2263336836301343920842272979678970700817828161 : Int) * 1315103002718749470738998702472264354025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P08LogArgument / pow2z q11EdgeS005G024082P08LogK) = N3.frac (2263336836301343920842272979678970700817828161) (2630206005437498941477997404944528708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2630206005437498941477997404944528708050000000 : Nat) := by decide +kernel
  have hInt17 : (946148386834 : Int) * 2630206005437498941477997404944528708050000000 ≤ (2263336836301343920842272979678970700817828161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2263336836301343920842272979678970700817828161 : Int) * 1099511627776 < ((946148386834 : Int)+1) * 2630206005437498941477997404944528708050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082P08LogArgument / pow2z q11EdgeS005G024082P08LogK)) = N3.frac (946148386834) 1099511627776 := root129_rdn_cert (946148386834 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P08LogDown = N3.frac (473074193417) (549755813888) := by simp only [q11EdgeS005G024082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (946148386834 : Int) * 549755813888 = (473074193417 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082P08LogArgument / pow2z q11EdgeS005G024082P08LogK)) = q11EdgeS005G024082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P08LogUp_exact : rup (q11EdgeS005G024082P08LogArgument / pow2z q11EdgeS005G024082P08LogK) = q11EdgeS005G024082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G024082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P08LogArgument = N3.frac (2263336836301343920842272979678970700817828161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2630206005437498941477997404944528708050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2263336836301343920842272979678970700817828161 : Int) * 1 * (2630206005437498941477997404944528708050000000 : Int) = (2263336836301343920842272979678970700817828161 : Int) * 1315103002718749470738998702472264354025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P08LogArgument / pow2z q11EdgeS005G024082P08LogK) = N3.frac (2263336836301343920842272979678970700817828161) (2630206005437498941477997404944528708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2630206005437498941477997404944528708050000000 : Nat) := by decide +kernel
  have hInt17 : ((946148386835 : Int)-1) * 2630206005437498941477997404944528708050000000 < (2263336836301343920842272979678970700817828161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2263336836301343920842272979678970700817828161 : Int) * 1099511627776 ≤ (946148386835 : Int) * 2630206005437498941477997404944528708050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082P08LogArgument / pow2z q11EdgeS005G024082P08LogK)) = N3.frac (946148386835) 1099511627776 := root129_rup_cert (946148386835 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P08LogUp = N3.frac (946148386835) (1099511627776) := by simp only [q11EdgeS005G024082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (946148386835 : Int) * 1099511627776 = (946148386835 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082P08LogArgument / pow2z q11EdgeS005G024082P08LogK)) = q11EdgeS005G024082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P08LogY_exact : logCoordinate q11EdgeS005G024082P08LogDown = q11EdgeS005G024082P08LogY := by
  have hBridge1 : q11EdgeS005G024082P08LogDown = N3.frac (473074193417) (549755813888) := by simp only [q11EdgeS005G024082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((473074193417 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-76681620471 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082P08LogDown - (1 : Rat)) = N3.frac (-76681620471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((473074193417 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1022830007305 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P08LogDown + (1 : Rat)) = N3.frac (1022830007305) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-76681620471 : Int) * 549755813888 * (1022830007305 : Int) = (-76681620471 : Int) * 549755813888 * (1022830007305 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082P08LogDown - (1 : Rat)) / (q11EdgeS005G024082P08LogDown + (1 : Rat))) = N3.frac (-76681620471) (1022830007305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082P08LogDown = ((q11EdgeS005G024082P08LogDown - (1 : Rat)) / (q11EdgeS005G024082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082P08LogDown = N3.frac (-76681620471) (1022830007305) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-76681620471 : Int) * 1022830007305 = (-76681620471 : Int) * 1022830007305 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082P08LogDown = q11EdgeS005G024082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082P08LogH0 : Rat := ((96680964072611065044500054821110372804044978903924193642239942417359776794208051019137733159779234812012670003207301808732 : Rat) / 96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125)
def q11EdgeS005G024082P08LogH1 : Rat := ((92552127394014425088319812132908586630622639164238600405719300729326319906861739447273380356884781 : Rat) / 276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375)
def q11EdgeS005G024082P08LogH2 : Rat := ((17704723987956847834163401618206266346483626033276710405029347927035663072 : Rat) / 88168101466431148166798867110241548457259920515630917048440288501759328125)
def q11EdgeS005G024082P08LogH3 : Rat := ((12092319235852958849387662941740861856441341270167 : Rat) / 84276126790454093953042951922802972782012660598125)
def q11EdgeS005G024082P08LogH4 : Rat := ((11560914100541536263349844 : Rat) / 103571941160511088982939475)
def q11EdgeS005G024082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P08LogP1 : Rat := ((5880070918058486261841 : Rat) / 1046181223843546353363025)
def q11EdgeS005G024082P08LogP2 : Rat := ((34575234001397169458711015122900134012709281 : Rat) / 1094495153122780440948609765231207438727437150625)
def q11EdgeS005G024082P08LogP3 : Rat := ((203304827936682443690704002803221694495263333629951263030376846321 : Rat) / 1145040278784820106062322949483656473470908058644557364265458292230640625)
def q11EdgeS005G024082P08LogP4 : Rat := ((1195446806251370921947125454999976615233854638851829475167215315202330676048833823536961 : Rat) / 1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625)
def q11EdgeS005G024082P08LogP5 : Rat := ((7029311999524583970699545197049093338835069325919479539881566552251939256237775773407286916506277889787405201 : Rat) / 1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625)
def q11EdgeS005G024082P08LogP6 : Rat := ((41332853062364054214325637914621878232285838355399752050662734696630110933210569945757494913469403651501530198664459638409651235041 : Rat) / 1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625)
theorem q11EdgeS005G024082P08LogH6_exact : hsum (q11EdgeS005G024082P08LogY ^ 2) 6 0 = q11EdgeS005G024082P08LogH6 := by
  have hBridge1 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge8 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082P08LogH5_exact : hsum (q11EdgeS005G024082P08LogY ^ 2) 5 1 = q11EdgeS005G024082P08LogH5 := by
  have hBridge1 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge8 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5880070918058486261841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1046181223843546353363025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH6)) = q11EdgeS005G024082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 5 0 q11EdgeS005G024082P08LogH6 q11EdgeS005G024082P08LogH5 q11EdgeS005G024082P08LogH6_exact hBridge32
theorem q11EdgeS005G024082P08LogH4_exact : hsum (q11EdgeS005G024082P08LogY ^ 2) 4 2 = q11EdgeS005G024082P08LogH4 := by
  have hBridge1 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge8 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P08LogH4 = N3.frac (11560914100541536263349844) (103571941160511088982939475) := by simp only [q11EdgeS005G024082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11507993462279009886993275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5880070918058486261841 : Int) * (1 : Int) * (11507993462279009886993275 : Int) = (5880070918058486261841 : Int) * 1046181223843546353363025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH5) = N3.frac (5880070918058486261841) (11507993462279009886993275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11507993462279009886993275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (103571941160511088982939475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11507993462279009886993275 + (5880070918058486261841 : Int) * 9) * (103571941160511088982939475 : Int) = (11560914100541536263349844 : Int) * 9 * 11507993462279009886993275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH5)) = N3.frac (11560914100541536263349844) (103571941160511088982939475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103571941160511088982939475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (103571941160511088982939475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11560914100541536263349844 : Int) * 103571941160511088982939475 = (11560914100541536263349844 : Int) * 103571941160511088982939475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH5)) = q11EdgeS005G024082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 4 1 q11EdgeS005G024082P08LogH5 q11EdgeS005G024082P08LogH4 q11EdgeS005G024082P08LogH5_exact hBridge32
theorem q11EdgeS005G024082P08LogH3_exact : hsum (q11EdgeS005G024082P08LogY ^ 2) 3 3 = q11EdgeS005G024082P08LogH3 := by
  have hBridge1 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge8 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P08LogH3 = N3.frac (12092319235852958849387662941740861856441341270167) (84276126790454093953042951922802972782012660598125) := by simp only [q11EdgeS005G024082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P08LogH4 = N3.frac (11560914100541536263349844) (103571941160511088982939475) := by simp only [q11EdgeS005G024082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (103571941160511088982939475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12039446684350584850434707417543281826001808656875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5880070918058486261841 : Int) * (11560914100541536263349844 : Int) * (12039446684350584850434707417543281826001808656875 : Int) = (7553221643196285564707932028225718634218944756 : Int) * 1046181223843546353363025 * 103571941160511088982939475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH4) = N3.frac (7553221643196285564707932028225718634218944756) (12039446684350584850434707417543281826001808656875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12039446684350584850434707417543281826001808656875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (84276126790454093953042951922802972782012660598125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12039446684350584850434707417543281826001808656875 + (7553221643196285564707932028225718634218944756 : Int) * 7) * (84276126790454093953042951922802972782012660598125 : Int) = (12092319235852958849387662941740861856441341270167 : Int) * 7 * 12039446684350584850434707417543281826001808656875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH4)) = N3.frac (12092319235852958849387662941740861856441341270167) (84276126790454093953042951922802972782012660598125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84276126790454093953042951922802972782012660598125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (84276126790454093953042951922802972782012660598125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12092319235852958849387662941740861856441341270167 : Int) * 84276126790454093953042951922802972782012660598125 = (12092319235852958849387662941740861856441341270167 : Int) * 84276126790454093953042951922802972782012660598125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH4)) = q11EdgeS005G024082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 3 2 q11EdgeS005G024082P08LogH4 q11EdgeS005G024082P08LogH3 q11EdgeS005G024082P08LogH4_exact hBridge32
theorem q11EdgeS005G024082P08LogH2_exact : hsum (q11EdgeS005G024082P08LogY ^ 2) 2 4 = q11EdgeS005G024082P08LogH2 := by
  have hBridge1 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge8 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P08LogH2 = N3.frac (17704723987956847834163401618206266346483626033276710405029347927035663072) (88168101466431148166798867110241548457259920515630917048440288501759328125) := by simp only [q11EdgeS005G024082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P08LogH3 = N3.frac (12092319235852958849387662941740861856441341270167) (84276126790454093953042951922802972782012660598125) := by simp only [q11EdgeS005G024082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (84276126790454093953042951922802972782012660598125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (88168101466431148166798867110241548457259920515630917048440288501759328125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5880070918058486261841 : Int) * (12092319235852958849387662941740861856441341270167 : Int) * (88168101466431148166798867110241548457259920515630917048440288501759328125 : Int) = (71103694670618200803628196157956655031641930150526995341290226683797447 : Int) * 1046181223843546353363025 * 84276126790454093953042951922802972782012660598125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH3) = N3.frac (71103694670618200803628196157956655031641930150526995341290226683797447) (88168101466431148166798867110241548457259920515630917048440288501759328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (88168101466431148166798867110241548457259920515630917048440288501759328125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (88168101466431148166798867110241548457259920515630917048440288501759328125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 88168101466431148166798867110241548457259920515630917048440288501759328125 + (71103694670618200803628196157956655031641930150526995341290226683797447 : Int) * 5) * (88168101466431148166798867110241548457259920515630917048440288501759328125 : Int) = (17704723987956847834163401618206266346483626033276710405029347927035663072 : Int) * 5 * 88168101466431148166798867110241548457259920515630917048440288501759328125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH3)) = N3.frac (17704723987956847834163401618206266346483626033276710405029347927035663072) (88168101466431148166798867110241548457259920515630917048440288501759328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88168101466431148166798867110241548457259920515630917048440288501759328125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (88168101466431148166798867110241548457259920515630917048440288501759328125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17704723987956847834163401618206266346483626033276710405029347927035663072 : Int) * 88168101466431148166798867110241548457259920515630917048440288501759328125 = (17704723987956847834163401618206266346483626033276710405029347927035663072 : Int) * 88168101466431148166798867110241548457259920515630917048440288501759328125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH3)) = q11EdgeS005G024082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 2 3 q11EdgeS005G024082P08LogH3 q11EdgeS005G024082P08LogH2 q11EdgeS005G024082P08LogH3_exact hBridge32
theorem q11EdgeS005G024082P08LogH1_exact : hsum (q11EdgeS005G024082P08LogY ^ 2) 1 5 = q11EdgeS005G024082P08LogH1 := by
  have hBridge1 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge8 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P08LogH1 = N3.frac (92552127394014425088319812132908586630622639164238600405719300729326319906861739447273380356884781) (276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375) := by simp only [q11EdgeS005G024082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P08LogH2 = N3.frac (17704723987956847834163401618206266346483626033276710405029347927035663072) (88168101466431148166798867110241548457259920515630917048440288501759328125) := by simp only [q11EdgeS005G024082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (88168101466431148166798867110241548457259920515630917048440288501759328125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (92239812296112912509385018784963966589058012756815363867075933482687654914907747931925258217578125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5880070918058486261841 : Int) * (17704723987956847834163401618206266346483626033276710405029347927035663072 : Int) * (92239812296112912509385018784963966589058012756815363867075933482687654914907747931925258217578125 : Int) = (104105032633837526311597782648206680521542135807745512881122415546221663984663838449374046435552 : Int) * 1046181223843546353363025 * 88168101466431148166798867110241548457259920515630917048440288501759328125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH2) = N3.frac (104105032633837526311597782648206680521542135807745512881122415546221663984663838449374046435552) (92239812296112912509385018784963966589058012756815363867075933482687654914907747931925258217578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (92239812296112912509385018784963966589058012756815363867075933482687654914907747931925258217578125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 92239812296112912509385018784963966589058012756815363867075933482687654914907747931925258217578125 + (104105032633837526311597782648206680521542135807745512881122415546221663984663838449374046435552 : Int) * 3) * (276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375 : Int) = (92552127394014425088319812132908586630622639164238600405719300729326319906861739447273380356884781 : Int) * 3 * 92239812296112912509385018784963966589058012756815363867075933482687654914907747931925258217578125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH2)) = N3.frac (92552127394014425088319812132908586630622639164238600405719300729326319906861739447273380356884781) (276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (92552127394014425088319812132908586630622639164238600405719300729326319906861739447273380356884781 : Int) * 276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375 = (92552127394014425088319812132908586630622639164238600405719300729326319906861739447273380356884781 : Int) * 276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH2)) = q11EdgeS005G024082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 1 4 q11EdgeS005G024082P08LogH2 q11EdgeS005G024082P08LogH1 q11EdgeS005G024082P08LogH2_exact hBridge32
theorem q11EdgeS005G024082P08LogH0_exact : hsum (q11EdgeS005G024082P08LogY ^ 2) 0 6 = q11EdgeS005G024082P08LogH0 := by
  have hBridge1 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge8 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P08LogH0 = N3.frac (96680964072611065044500054821110372804044978903924193642239942417359776794208051019137733159779234812012670003207301808732) (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125) := by simp only [q11EdgeS005G024082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P08LogH1 = N3.frac (92552127394014425088319812132908586630622639164238600405719300729326319906861739447273380356884781) (276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375) := by simp only [q11EdgeS005G024082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (5880070918058486261841 : Int) * (92552127394014425088319812132908586630622639164238600405719300729326319906861739447273380356884781 : Int) * (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 : Int) = (181404357564662792063675608482595294360787003024214349160571727092178717090901661394803748219322870457320302442877980607 : Int) * 1046181223843546353363025 * 276719436888338737528155056354891899767174038270446091601227800448062964744723243795775774652734375 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH1) = N3.frac (181404357564662792063675608482595294360787003024214349160571727092178717090901661394803748219322870457320302442877980607) (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 + (181404357564662792063675608482595294360787003024214349160571727092178717090901661394803748219322870457320302442877980607 : Int) * 1) * (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 : Int) = (96680964072611065044500054821110372804044978903924193642239942417359776794208051019137733159779234812012670003207301808732 : Int) * 1 * 96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH1)) = N3.frac (96680964072611065044500054821110372804044978903924193642239942417359776794208051019137733159779234812012670003207301808732) (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (96680964072611065044500054821110372804044978903924193642239942417359776794208051019137733159779234812012670003207301808732 : Int) * 96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 = (96680964072611065044500054821110372804044978903924193642239942417359776794208051019137733159779234812012670003207301808732 : Int) * 96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P08LogY ^ 2) * q11EdgeS005G024082P08LogH1)) = q11EdgeS005G024082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 0 5 q11EdgeS005G024082P08LogH1 q11EdgeS005G024082P08LogH0 q11EdgeS005G024082P08LogH1_exact hBridge32
theorem q11EdgeS005G024082P08LogP0_exact : (q11EdgeS005G024082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P08LogP0 := by
  have hBridge1 : q11EdgeS005G024082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082P08LogP1_exact : (q11EdgeS005G024082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P08LogP1 := by
  have hBridge1 : q11EdgeS005G024082P08LogP1 = N3.frac (5880070918058486261841) (1046181223843546353363025) := by simp only [q11EdgeS005G024082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge10 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (5880070918058486261841 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1 * 1046181223843546353363025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P08LogP0 * (q11EdgeS005G024082P08LogY ^ 2)) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5880070918058486261841 : Int) * 1046181223843546353363025 = (5880070918058486261841 : Int) * 1046181223843546353363025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P08LogP0 * (q11EdgeS005G024082P08LogY ^ 2)) = q11EdgeS005G024082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 0 q11EdgeS005G024082P08LogP0 q11EdgeS005G024082P08LogP1 q11EdgeS005G024082P08LogP0_exact hBridge19
theorem q11EdgeS005G024082P08LogP2_exact : (q11EdgeS005G024082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P08LogP2 := by
  have hBridge1 : q11EdgeS005G024082P08LogP2 = N3.frac (34575234001397169458711015122900134012709281) (1094495153122780440948609765231207438727437150625) := by simp only [q11EdgeS005G024082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P08LogP1 = N3.frac (5880070918058486261841) (1046181223843546353363025) := by simp only [q11EdgeS005G024082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge10 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge9.trans hBridge8
  have hInt11 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1094495153122780440948609765231207438727437150625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5880070918058486261841 : Int) * (5880070918058486261841 : Int) * (1094495153122780440948609765231207438727437150625 : Int) = (34575234001397169458711015122900134012709281 : Int) * 1046181223843546353363025 * 1046181223843546353363025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P08LogP1 * (q11EdgeS005G024082P08LogY ^ 2)) = N3.frac (34575234001397169458711015122900134012709281) (1094495153122780440948609765231207438727437150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1094495153122780440948609765231207438727437150625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1094495153122780440948609765231207438727437150625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (34575234001397169458711015122900134012709281 : Int) * 1094495153122780440948609765231207438727437150625 = (34575234001397169458711015122900134012709281 : Int) * 1094495153122780440948609765231207438727437150625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P08LogP1 * (q11EdgeS005G024082P08LogY ^ 2)) = q11EdgeS005G024082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 1 q11EdgeS005G024082P08LogP1 q11EdgeS005G024082P08LogP2 q11EdgeS005G024082P08LogP1_exact hBridge19
theorem q11EdgeS005G024082P08LogP3_exact : (q11EdgeS005G024082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P08LogP3 := by
  have hBridge1 : q11EdgeS005G024082P08LogP3 = N3.frac (203304827936682443690704002803221694495263333629951263030376846321) (1145040278784820106062322949483656473470908058644557364265458292230640625) := by simp only [q11EdgeS005G024082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P08LogP2 = N3.frac (34575234001397169458711015122900134012709281) (1094495153122780440948609765231207438727437150625) := by simp only [q11EdgeS005G024082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge10 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge9.trans hBridge8
  have hInt11 : (1094495153122780440948609765231207438727437150625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1145040278784820106062322949483656473470908058644557364265458292230640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (34575234001397169458711015122900134012709281 : Int) * (5880070918058486261841 : Int) * (1145040278784820106062322949483656473470908058644557364265458292230640625 : Int) = (203304827936682443690704002803221694495263333629951263030376846321 : Int) * 1094495153122780440948609765231207438727437150625 * 1046181223843546353363025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P08LogP2 * (q11EdgeS005G024082P08LogY ^ 2)) = N3.frac (203304827936682443690704002803221694495263333629951263030376846321) (1145040278784820106062322949483656473470908058644557364265458292230640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1145040278784820106062322949483656473470908058644557364265458292230640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1145040278784820106062322949483656473470908058644557364265458292230640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (203304827936682443690704002803221694495263333629951263030376846321 : Int) * 1145040278784820106062322949483656473470908058644557364265458292230640625 = (203304827936682443690704002803221694495263333629951263030376846321 : Int) * 1145040278784820106062322949483656473470908058644557364265458292230640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P08LogP2 * (q11EdgeS005G024082P08LogY ^ 2)) = q11EdgeS005G024082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 2 q11EdgeS005G024082P08LogP2 q11EdgeS005G024082P08LogP3 q11EdgeS005G024082P08LogP2_exact hBridge19
theorem q11EdgeS005G024082P08LogP4_exact : (q11EdgeS005G024082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P08LogP4 := by
  have hBridge1 : q11EdgeS005G024082P08LogP4 = N3.frac (1195446806251370921947125454999976615233854638851829475167215315202330676048833823536961) (1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625) := by simp only [q11EdgeS005G024082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P08LogP3 = N3.frac (203304827936682443690704002803221694495263333629951263030376846321) (1145040278784820106062322949483656473470908058644557364265458292230640625) := by simp only [q11EdgeS005G024082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge10 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge9.trans hBridge8
  have hInt11 : (1145040278784820106062322949483656473470908058644557364265458292230640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (203304827936682443690704002803221694495263333629951263030376846321 : Int) * (5880070918058486261841 : Int) * (1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625 : Int) = (1195446806251370921947125454999976615233854638851829475167215315202330676048833823536961 : Int) * 1145040278784820106062322949483656473470908058644557364265458292230640625 * 1046181223843546353363025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P08LogP3 * (q11EdgeS005G024082P08LogY ^ 2)) = N3.frac (1195446806251370921947125454999976615233854638851829475167215315202330676048833823536961) (1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1195446806251370921947125454999976615233854638851829475167215315202330676048833823536961 : Int) * 1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625 = (1195446806251370921947125454999976615233854638851829475167215315202330676048833823536961 : Int) * 1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P08LogP3 * (q11EdgeS005G024082P08LogY ^ 2)) = q11EdgeS005G024082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 3 q11EdgeS005G024082P08LogP3 q11EdgeS005G024082P08LogP4 q11EdgeS005G024082P08LogP3_exact hBridge19
theorem q11EdgeS005G024082P08LogP5_exact : (q11EdgeS005G024082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P08LogP5 := by
  have hBridge1 : q11EdgeS005G024082P08LogP5 = N3.frac (7029311999524583970699545197049093338835069325919479539881566552251939256237775773407286916506277889787405201) (1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625) := by simp only [q11EdgeS005G024082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P08LogP4 = N3.frac (1195446806251370921947125454999976615233854638851829475167215315202330676048833823536961) (1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625) := by simp only [q11EdgeS005G024082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge10 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge9.trans hBridge8
  have hInt11 : (1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1195446806251370921947125454999976615233854638851829475167215315202330676048833823536961 : Int) * (5880070918058486261841 : Int) * (1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625 : Int) = (7029311999524583970699545197049093338835069325919479539881566552251939256237775773407286916506277889787405201 : Int) * 1197919640209258604017987256947583981676078087750848881390596538736203310583217505609418937890625 * 1046181223843546353363025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P08LogP4 * (q11EdgeS005G024082P08LogY ^ 2)) = N3.frac (7029311999524583970699545197049093338835069325919479539881566552251939256237775773407286916506277889787405201) (1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7029311999524583970699545197049093338835069325919479539881566552251939256237775773407286916506277889787405201 : Int) * 1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625 = (7029311999524583970699545197049093338835069325919479539881566552251939256237775773407286916506277889787405201 : Int) * 1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P08LogP4 * (q11EdgeS005G024082P08LogY ^ 2)) = q11EdgeS005G024082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 4 q11EdgeS005G024082P08LogP4 q11EdgeS005G024082P08LogP5 q11EdgeS005G024082P08LogP4_exact hBridge19
theorem q11EdgeS005G024082P08LogP6_exact : (q11EdgeS005G024082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P08LogP6 := by
  have hBridge1 : q11EdgeS005G024082P08LogP6 = N3.frac (41332853062364054214325637914621878232285838355399752050662734696630110933210569945757494913469403651501530198664459638409651235041) (1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625) := by simp only [q11EdgeS005G024082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P08LogP5 = N3.frac (7029311999524583970699545197049093338835069325919479539881566552251939256237775773407286916506277889787405201) (1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625) := by simp only [q11EdgeS005G024082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge10 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge9.trans hBridge8
  have hInt11 : (1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7029311999524583970699545197049093338835069325919479539881566552251939256237775773407286916506277889787405201 : Int) * (5880070918058486261841 : Int) * (1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625 : Int) = (41332853062364054214325637914621878232285838355399752050662734696630110933210569945757494913469403651501530198664459638409651235041 : Int) * 1253241035260342886395277652112049058567327167544155575234797021951527247754768173477180901448830025215004541568369140625 * 1046181223843546353363025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P08LogP5 * (q11EdgeS005G024082P08LogY ^ 2)) = N3.frac (41332853062364054214325637914621878232285838355399752050662734696630110933210569945757494913469403651501530198664459638409651235041) (1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41332853062364054214325637914621878232285838355399752050662734696630110933210569945757494913469403651501530198664459638409651235041 : Int) * 1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625 = (41332853062364054214325637914621878232285838355399752050662734696630110933210569945757494913469403651501530198664459638409651235041 : Int) * 1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P08LogP5 * (q11EdgeS005G024082P08LogY ^ 2)) = q11EdgeS005G024082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08LogY ^ 2) 5 q11EdgeS005G024082P08LogP5 q11EdgeS005G024082P08LogP6 q11EdgeS005G024082P08LogP5_exact hBridge19
def q11EdgeS005G024082P08LogPositive : QI := ⟨((149238145071 : Rat) / 274877906944), ((298476290143 : Rat) / 549755813888)⟩
theorem q11EdgeS005G024082P08LogPositive_exact : logPos q11EdgeS005G024082P08LogArgument q11EdgeS005G024082P08LogK = q11EdgeS005G024082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082P08LogArgument q11EdgeS005G024082P08LogK q11EdgeS005G024082P08LogDown q11EdgeS005G024082P08LogUp q11EdgeS005G024082P08LogY q11EdgeS005G024082P08LogH0 q11EdgeS005G024082P08LogP6 q11EdgeS005G024082P08LogPositive
    q11EdgeS005G024082P08LogDown_exact q11EdgeS005G024082P08LogUp_exact q11EdgeS005G024082P08LogY_exact q11EdgeS005G024082P08LogH0_exact q11EdgeS005G024082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P08LogDown = N3.frac (473074193417) (549755813888) := by simp only [q11EdgeS005G024082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P08LogUp = N3.frac (946148386835) (1099511627776) := by simp only [q11EdgeS005G024082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P08LogY = N3.frac (-76681620471) (1022830007305) := by simp only [q11EdgeS005G024082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082P08LogH0 = N3.frac (96680964072611065044500054821110372804044978903924193642239942417359776794208051019137733159779234812012670003207301808732) (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125) := by simp only [q11EdgeS005G024082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P08LogP6 = N3.frac (41332853062364054214325637914621878232285838355399752050662734696630110933210569945757494913469403651501530198664459638409651235041) (1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625) := by simp only [q11EdgeS005G024082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (473074193417 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1022830007305 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-76681620471 : Int) * 1 < (0 : Int) * 1022830007305 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G024082P08LogY) = N3.frac (76681620471) (1022830007305) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76681620471) (1022830007305))
  have hInt18 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-76681620471 : Int) * (96680964072611065044500054821110372804044978903924193642239942417359776794208051019137733159779234812012670003207301808732 : Int) * (98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125 : Int) = (-7413652993786348175737447929731079406161097125923916589428954418764876685994734839262124411833462886001546592829308670033139057752772 : Int) * 1022830007305 * 96499559715046402252436379212627777509684191900899979293079370690267598077117149357742929411559911941555349700764423828125 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0) = N3.frac (-7413652993786348175737447929731079406161097125923916589428954418764876685994734839262124411833462886001546592829308670033139057752772) (98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-7413652993786348175737447929731079406161097125923916589428954418764876685994734839262124411833462886001546592829308670033139057752772 : Int) * (98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125 : Int) = (-14827305987572696351474895859462158812322194251847833178857908837529753371989469678524248823666925772003093185658617340066278115505544 : Int) * 1 * 98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0)) = N3.frac (-14827305987572696351474895859462158812322194251847833178857908837529753371989469678524248823666925772003093185658617340066278115505544) (98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1341050056207434479440874102626227252835328060355637501470312599094569783397164347608630783410821171800806731352249707692144944309793793431192358131103515625 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (76681620471 : Int) * (41332853062364054214325637914621878232285838355399752050662734696630110933210569945757494913469403651501530198664459638409651235041 : Int) * (1341050056207434479440874102626227252835328060355637501470312599094569783397164347608630783410821171800806731352249707692144944309793793431192358131103515625 : Int) = (3169470151511810499295786657774002768081319035556818600236423786029953489251080554106175281558373796675141887969733325068826770028890378124311 : Int) * 1022830007305 * 1311117240039618549467126109684767773323132364351999432827504807533653847035991313327448588283301462013520869884027407476633196809820097900390625 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) = N3.frac (3169470151511810499295786657774002768081319035556818600236423786029953489251080554106175281558373796675141887969733325068826770028890378124311) (1341050056207434479440874102626227252835328060355637501470312599094569783397164347608630783410821171800806731352249707692144944309793793431192358131103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1022830007305 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-76681620471 : Int) * (-76681620471 : Int) * (1046181223843546353363025 : Int) = (5880070918058486261841 : Int) * 1022830007305 * 1022830007305 := by decide +kernel
  have hBridge37 : (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) = N3.frac (5880070918058486261841) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G024082P08LogY ^ 2) = (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogY) := pow_two q11EdgeS005G024082P08LogY
  have hBridge39 : (q11EdgeS005G024082P08LogY ^ 2) = N3.frac (5880070918058486261841) (1046181223843546353363025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1046181223843546353363025 - (5880070918058486261841 : Int) * 1) * (1046181223843546353363025 : Int) = (1040301152925487867101184 : Int) * 1 * 1046181223843546353363025 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2)) = N3.frac (1040301152925487867101184) (1046181223843546353363025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1341050056207434479440874102626227252835328060355637501470312599094569783397164347608630783410821171800806731352249707692144944309793793431192358131103515625 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1046181223843546353363025 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1333512672381909729774476067076569805957620026367004552937984050896194673515497721753366606243450002696192085267781709255397964496007138009468108800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1040301152925487867101184 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (3169470151511810499295786657774002768081319035556818600236423786029953489251080554106175281558373796675141887969733325068826770028890378124311 : Int) * 1046181223843546353363025 * (1333512672381909729774476067076569805957620026367004552937984050896194673515497721753366606243450002696192085267781709255397964496007138009468108800000000000 : Int) = (3169470151511810499295786657774002768081319035556818600236423786029953489251080554106175281558373796675141887969733325068826770028890378124311 : Int) * 1341050056207434479440874102626227252835328060355637501470312599094569783397164347608630783410821171800806731352249707692144944309793793431192358131103515625 * (1040301152925487867101184 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2))) = N3.frac (3169470151511810499295786657774002768081319035556818600236423786029953489251080554106175281558373796675141887969733325068826770028890378124311) (1333512672381909729774476067076569805957620026367004552937984050896194673515497721753366606243450002696192085267781709255397964496007138009468108800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1333512672381909729774476067076569805957620026367004552937984050896194673515497721753366606243450002696192085267781709255397964496007138009468108800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (666756336190954864887238033538284902978810013183502276468992025448097336757748860876683303121725001348096042633890854627698982248003569004734054400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (3169470151511810499295786657774002768081319035556818600236423786029953489251080554106175281558373796675141887969733325068826770028890378124311 : Int) * (666756336190954864887238033538284902978810013183502276468992025448097336757748860876683303121725001348096042633890854627698982248003569004734054400000000000 : Int) = (3169470151511810499295786657774002768081319035556818600236423786029953489251080554106175281558373796675141887969733325068826770028890378124311 : Int) * 1 * 1333512672381909729774476067076569805957620026367004552937984050896194673515497721753366606243450002696192085267781709255397964496007138009468108800000000000 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2)))) = N3.frac (3169470151511810499295786657774002768081319035556818600236423786029953489251080554106175281558373796675141887969733325068826770028890378124311) (666756336190954864887238033538284902978810013183502276468992025448097336757748860876683303121725001348096042633890854627698982248003569004734054400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G024082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G024082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G024082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G024082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((946148386835 : Int) * 549755813888 - (473074193417 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G024082P08LogUp - q11EdgeS005G024082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (946148386834 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (473074193417 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (946148386834 : Int) = (1 : Int) * 1099511627776 * (473074193417 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P08LogUp - q11EdgeS005G024082P08LogDown) / q11EdgeS005G024082P08LogDown) = N3.frac (1) (946148386834) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (666756336190954864887238033538284902978810013183502276468992025448097336757748860876683303121725001348096042633890854627698982248003569004734054400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1466863939620100702751923673784226786553382029003705008231782455985814140867047493928703266867795002965811293794559880180937760945607851810414919680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-14827305987572696351474895859462158812322194251847833178857908837529753371989469678524248823666925772003093185658617340066278115505544 : Int) * 666756336190954864887238033538284902978810013183502276468992025448097336757748860876683303121725001348096042633890854627698982248003569004734054400000000000 - (3169470151511810499295786657774002768081319035556818600236423786029953489251080554106175281558373796675141887969733325068826770028890378124311 : Int) * 98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125) * (1466863939620100702751923673784226786553382029003705008231782455985814140867047493928703266867795002965811293794559880180937760945607851810414919680000000000 : Int) = (-220355193052162194141201903761530640637991838012378620856707159978708948213071401376719896886152076392160386033158324522295170742424314194207775388459887257 : Int) * 98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125 * 666756336190954864887238033538284902978810013183502276468992025448097336757748860876683303121725001348096042633890854627698982248003569004734054400000000000 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2))))) = N3.frac (-220355193052162194141201903761530640637991838012378620856707159978708948213071401376719896886152076392160386033158324522295170742424314194207775388459887257) (1466863939620100702751923673784226786553382029003705008231782455985814140867047493928703266867795002965811293794559880180937760945607851810414919680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G024082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1466863939620100702751923673784226786553382029003705008231782455985814140867047493928703266867795002965811293794559880180937760945607851810414919680000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-220355193052162194141201903761530640637991838012378620856707159978708948213071401376719896886152076392160386033158324522295170742424314194207775388459887257 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1466863939620100702751923673784226786553382029003705008231782455985814140867047493928703266867795002965811293794559880180937760945607851810414919680000000000) * (71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000 : Int) = (38886592332058811612818804869744684074756986042233927264126782462649912251145224943187540392929181759548317677778808268676154890224001082614589253261039109686074347 : Int) * 1466863939620100702751923673784226786553382029003705008231782455985814140867047493928703266867795002965811293794559880180937760945607851810414919680000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2))))) + ((q11EdgeS005G024082P08LogK : Rat) * L2.lo)) = N3.frac (38886592332058811612818804869744684074756986042233927264126782462649912251145224943187540392929181759548317677778808268676154890224001082614589253261039109686074347) (71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (666756336190954864887238033538284902978810013183502276468992025448097336757748860876683303121725001348096042633890854627698982248003569004734054400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-14827305987572696351474895859462158812322194251847833178857908837529753371989469678524248823666925772003093185658617340066278115505544 : Int) * 666756336190954864887238033538284902978810013183502276468992025448097336757748860876683303121725001348096042633890854627698982248003569004734054400000000000 + (3169470151511810499295786657774002768081319035556818600236423786029953489251080554106175281558373796675141887969733325068826770028890378124311 : Int) * 98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125) * (7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000 : Int) = (-1101775965260741242362676258976668695883488162000995315264753549884339539742064347906835960658570046104607645942264769489940519578970056782098241353980701443 : Int) * 98702645368270195334273470204099819818476196710240547656414721459071210233622537830920976548337924082626215067494705188205209814453125 * 666756336190954864887238033538284902978810013183502276468992025448097336757748860876683303121725001348096042633890854627698982248003569004734054400000000000 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2))))) = N3.frac (-1101775965260741242362676258976668695883488162000995315264753549884339539742064347906835960658570046104607645942264769489940519578970056782098241353980701443) (7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (946148386834 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1101775965260741242362676258976668695883488162000995315264753549884339539742064347906835960658570046104607645942264769489940519578970056782098241353980701443 : Int) * 946148386834 + (1 : Int) * 7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000) * (7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000 : Int) = (-1101775965252989477628771685444284945621599445726895238987268824115609378859236274755045344528881755876758606452593265114952593792702575162168743753980701443 : Int) * 7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000 * 946148386834 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2))))) + ((q11EdgeS005G024082P08LogUp - q11EdgeS005G024082P08LogDown) / q11EdgeS005G024082P08LogDown)) = N3.frac (-1101775965252989477628771685444284945621599445726895238987268824115609378859236274755045344528881755876758606452593265114952593792702575162168743753980701443) (7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G024082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1101775965252989477628771685444284945621599445726895238987268824115609378859236274755045344528881755876758606452593265114952593792702575162168743753980701443 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000) * (71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000 : Int) = (38886592332135193381222829801985589944699557943639386240972816504866258806294440220614134246505489020814790725118040031482329854954389707710046499286886513016661013 : Int) * 7334319698100503513759618368921133932766910145018525041158912279929070704335237469643516334338975014829056468972799400904688804728039259052074598400000000000 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2))))) + ((q11EdgeS005G024082P08LogUp - q11EdgeS005G024082P08LogDown) / q11EdgeS005G024082P08LogDown)) + ((q11EdgeS005G024082P08LogK : Rat) * L2.hi)) = N3.frac (38886592332135193381222829801985589944699557943639386240972816504866258806294440220614134246505489020814790725118040031482329854954389707710046499286886513016661013) (71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (596952580284 : Int) * 71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000 ≤ (38886592332058811612818804869744684074756986042233927264126782462649912251145224943187540392929181759548317677778808268676154890224001082614589253261039109686074347 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (38886592332058811612818804869744684074756986042233927264126782462649912251145224943187540392929181759548317677778808268676154890224001082614589253261039109686074347 : Int) * 1099511627776 < ((596952580284 : Int)+1) * 71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2))))) + ((q11EdgeS005G024082P08LogK : Rat) * L2.lo))) = N3.frac (596952580284) 1099511627776 := root129_rdn_cert (596952580284 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((596952580286 : Int)-1) * 71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000 < (38886592332135193381222829801985589944699557943639386240972816504866258806294440220614134246505489020814790725118040031482329854954389707710046499286886513016661013 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (38886592332135193381222829801985589944699557943639386240972816504866258806294440220614134246505489020814790725118040031482329854954389707710046499286886513016661013 : Int) * 1099511627776 ≤ (596952580286 : Int) * 71624215801762729626558773133995448562176856884946533605067502733682331097023803414487464202529052879190004579812494149459851608672258389180416000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2))))) + ((q11EdgeS005G024082P08LogUp - q11EdgeS005G024082P08LogDown) / q11EdgeS005G024082P08LogDown)) + ((q11EdgeS005G024082P08LogK : Rat) * L2.hi))) = N3.frac (596952580286) 1099511627776 := root129_rup_cert (596952580286 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G024082P08LogPositive.lo = N3.frac (149238145071) (274877906944) := by simp only [q11EdgeS005G024082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G024082P08LogPositive.hi = N3.frac (298476290143) (549755813888) := by simp only [q11EdgeS005G024082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (596952580284 : Int) * 274877906944 = (149238145071 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2))))) + ((q11EdgeS005G024082P08LogK : Rat) * L2.lo))) = q11EdgeS005G024082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (596952580286 : Int) * 549755813888 = (298476290143 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G024082P08LogY * q11EdgeS005G024082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P08LogY) * q11EdgeS005G024082P08LogP6) / ((1 : Rat) - (q11EdgeS005G024082P08LogY ^ 2))))) + ((q11EdgeS005G024082P08LogUp - q11EdgeS005G024082P08LogDown) / q11EdgeS005G024082P08LogDown)) + ((q11EdgeS005G024082P08LogK : Rat) * L2.hi))) = q11EdgeS005G024082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G024082P08LogValue : QI := ⟨((149238145071 : Rat) / 274877906944), ((298476290143 : Rat) / 549755813888)⟩
theorem q11EdgeS005G024082P08LogValue_exact : logI q11EdgeS005G024082P08LogArgument = q11EdgeS005G024082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082P08LogArgument q11EdgeS005G024082P08LogK q11EdgeS005G024082P08LogPositive q11EdgeS005G024082P08LogValue q11EdgeS005G024082P08LogK_exact q11EdgeS005G024082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P08LogArgument = N3.frac (2263336836301343920842272979678970700817828161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (2263336836301343920842272979678970700817828161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P08LogPositive.lo = N3.frac (149238145071) (274877906944) := by simp only [q11EdgeS005G024082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082P08LogPositive.hi = N3.frac (298476290143) (549755813888) := by simp only [q11EdgeS005G024082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082P08LogValue.lo = N3.frac (149238145071) (274877906944) := by simp only [q11EdgeS005G024082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082P08LogValue.hi = N3.frac (298476290143) (549755813888) := by simp only [q11EdgeS005G024082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (149238145071 : Int) * 274877906944 = (149238145071 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P08LogPositive.lo = q11EdgeS005G024082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (298476290143 : Int) * 549755813888 = (298476290143 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082P08LogPositive.hi = q11EdgeS005G024082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082P08AtanMagnitude : Rat := ((37994341360240510046881 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082P08AtanReduced : Rat := ((28631571051950000000000 : Rat) / 37994341360240510046881)
def q11EdgeS005G024082P08AtanRatio : Rat := ((543260127078469859357 : Rat) / 237872078596812040187524)
def q11EdgeS005G024082P08AtanDown : Rat := ((2511101051 : Rat) / 1099511627776)
def q11EdgeS005G024082P08AtanUp : Rat := ((627775263 : Rat) / 274877906944)
def q11EdgeS005G024082P08AtanIndex : Nat := 3
theorem q11EdgeS005G024082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082P08AtanArgument = q11EdgeS005G024082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082P08AtanArgument = N3.frac (-37994341360240510046881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-37994341360240510046881 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G024082P08AtanArgument) = N3.frac (37994341360240510046881) (28631571051950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-37994341360240510046881) (28631571051950000000000))
  have hBridge8 : q11EdgeS005G024082P08AtanMagnitude = N3.frac (37994341360240510046881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (37994341360240510046881 : Int) * 28631571051950000000000 = (37994341360240510046881 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G024082P08AtanArgument) = q11EdgeS005G024082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G024082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082P08AtanMagnitude = q11EdgeS005G024082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G024082P08AtanMagnitude = N3.frac (37994341360240510046881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 28631571051950000000000 < (37994341360240510046881 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G024082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (37994341360240510046881 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (37994341360240510046881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 28631571051950000000000 * (37994341360240510046881 : Int) = (28631571051950000000000 : Int) * 1 * (37994341360240510046881 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G024082P08AtanMagnitude) = N3.frac (28631571051950000000000) (37994341360240510046881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G024082P08AtanReduced = N3.frac (28631571051950000000000) (37994341360240510046881) := by simp only [q11EdgeS005G024082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (37994341360240510046881 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (37994341360240510046881 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (28631571051950000000000 : Int) * 37994341360240510046881 = (28631571051950000000000 : Int) * 37994341360240510046881 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G024082P08AtanMagnitude) = q11EdgeS005G024082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G024082P08AtanIndex_exact : atIdx q11EdgeS005G024082P08AtanReduced = q11EdgeS005G024082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G024082P08AtanReduced = N3.frac (28631571051950000000000) (37994341360240510046881) := by simp only [q11EdgeS005G024082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (37994341360240510046881 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 37994341360240510046881 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (37994341360240510046881 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 37994341360240510046881 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (37994341360240510046881 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 37994341360240510046881 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G024082P08AtanIndex]
theorem q11EdgeS005G024082P08AtanRatio_exact : (q11EdgeS005G024082P08AtanReduced - (q11EdgeS005G024082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082P08AtanReduced * ((q11EdgeS005G024082P08AtanIndex : Rat) / 4)) = q11EdgeS005G024082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G024082P08AtanReduced = N3.frac (28631571051950000000000) (37994341360240510046881) := by simp only [q11EdgeS005G024082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G024082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G024082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G024082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (37994341360240510046881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (151977365440962040187524 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((28631571051950000000000 : Int) * 4 - (3 : Int) * 37994341360240510046881) * (151977365440962040187524 : Int) = (543260127078469859357 : Int) * 37994341360240510046881 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P08AtanReduced - ((q11EdgeS005G024082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (543260127078469859357) (151977365440962040187524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (37994341360240510046881 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (37994341360240510046881 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28631571051950000000000 : Int) * (3 : Int) * (37994341360240510046881 : Int) = (21473678288962500000000 : Int) * 37994341360240510046881 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P08AtanReduced * ((q11EdgeS005G024082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (21473678288962500000000) (37994341360240510046881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (37994341360240510046881 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37994341360240510046881 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 37994341360240510046881 + (21473678288962500000000 : Int) * 1) * (37994341360240510046881 : Int) = (59468019649203010046881 : Int) * 1 * 37994341360240510046881 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082P08AtanReduced * ((q11EdgeS005G024082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (59468019649203010046881) (37994341360240510046881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (151977365440962040187524 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (37994341360240510046881 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (237872078596812040187524 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59468019649203010046881 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (543260127078469859357 : Int) * 37994341360240510046881 * (237872078596812040187524 : Int) = (543260127078469859357 : Int) * 151977365440962040187524 * (59468019649203010046881 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082P08AtanReduced - ((q11EdgeS005G024082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P08AtanReduced * ((q11EdgeS005G024082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (543260127078469859357) (237872078596812040187524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082P08AtanRatio = N3.frac (543260127078469859357) (237872078596812040187524) := by simp only [q11EdgeS005G024082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (237872078596812040187524 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (237872078596812040187524 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (543260127078469859357 : Int) * 237872078596812040187524 = (543260127078469859357 : Int) * 237872078596812040187524 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082P08AtanReduced - ((q11EdgeS005G024082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P08AtanReduced * ((q11EdgeS005G024082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082P08AtanDown_exact : rdn q11EdgeS005G024082P08AtanRatio = q11EdgeS005G024082P08AtanDown := by
  have hBridge1 : q11EdgeS005G024082P08AtanRatio = N3.frac (543260127078469859357) (237872078596812040187524) := by simp only [q11EdgeS005G024082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (237872078596812040187524 : Nat) := by decide +kernel
  have hInt3 : (2511101051 : Int) * 237872078596812040187524 ≤ (543260127078469859357 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (543260127078469859357 : Int) * 1099511627776 < ((2511101051 : Int)+1) * 237872078596812040187524 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082P08AtanRatio) = N3.frac (2511101051) 1099511627776 := root129_rdn_cert (2511101051 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2511101051 : Int) * 1099511627776 = (2511101051 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082P08AtanRatio) = q11EdgeS005G024082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082P08AtanUp_exact : rup q11EdgeS005G024082P08AtanRatio = q11EdgeS005G024082P08AtanUp := by
  have hBridge1 : q11EdgeS005G024082P08AtanRatio = N3.frac (543260127078469859357) (237872078596812040187524) := by simp only [q11EdgeS005G024082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (237872078596812040187524 : Nat) := by decide +kernel
  have hInt3 : ((2511101052 : Int)-1) * 237872078596812040187524 < (543260127078469859357 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (543260127078469859357 : Int) * 1099511627776 ≤ (2511101052 : Int) * 237872078596812040187524 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082P08AtanRatio) = N3.frac (2511101052) 1099511627776 := root129_rup_cert (2511101052 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P08AtanUp = N3.frac (627775263) (274877906944) := by simp only [q11EdgeS005G024082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2511101052 : Int) * 274877906944 = (627775263 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082P08AtanRatio) = q11EdgeS005G024082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082P08AtanH0 : Rat := ((8947480271224308786791521603398194684634585116152812620367818724363165227232644928401814699413493548329762792394825891652253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G024082P08AtanH1 : Rat := ((2467057305748153789327886079580486175564229063207559382328306116767263816725514900038980430615015387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G024082P08AtanH2 : Rat := ((1224420454145178207502723387212534343915485068594706114000741498795270202093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G024082P08AtanH3 : Rat := ((144688075124408518627487121784167968491244469699535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G024082P08AtanH4 : Rat := ((13298127265104525922026527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P08AtanP1 : Rat := ((6305628488333304601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082P08AtanP2 : Rat := ((39760950632880556118605238533047769201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082P08AtanP3 : Rat := ((250717783033905771948832850157791170644441910115479393801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082P08AtanP4 : Rat := ((1580933195230364696145912231096206026307997600458270859047273926162564178401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082P08AtanP5 : Rat := ((9968777393996385658491039777281275702171527873897697227358424393374952078550976802306838123001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082P08AtanP6 : Rat := ((62859406729436648948979524629711465531636854086818667165999744130842722218568358530788696566852690212646437227601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082P08AtanH6_exact : hsum (-q11EdgeS005G024082P08AtanDown ^ 2) 6 0 = q11EdgeS005G024082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge8 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (-6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082P08AtanH5_exact : hsum (-q11EdgeS005G024082P08AtanDown ^ 2) 5 1 = q11EdgeS005G024082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge8 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (-6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-6305628488333304601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH6)) = q11EdgeS005G024082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P08AtanDown ^ 2) 5 0 q11EdgeS005G024082P08AtanH6 q11EdgeS005G024082P08AtanH5 q11EdgeS005G024082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_56ac607e51df7e08 : q11EdgeS005G024082P08AtanH4 = N3.frac (13298127265104525922026527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanH4_exact : hsum (-q11EdgeS005G024082P08AtanDown ^ 2) 4 2 = q11EdgeS005G024082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge8 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (-6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P08AtanH4 = N3.frac (13298127265104525922026527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56ac607e51df7e08
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6305628488333304601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6305628488333304601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH5) = N3.frac (-6305628488333304601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6305628488333304601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13298127265104525922026527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH5)) = N3.frac (13298127265104525922026527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13298127265104525922026527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13298127265104525922026527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH5)) = q11EdgeS005G024082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P08AtanDown ^ 2) 4 1 q11EdgeS005G024082P08AtanH5 q11EdgeS005G024082P08AtanH4 q11EdgeS005G024082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b666ee4c6d0b90c1 : q11EdgeS005G024082P08AtanH3 = N3.frac (144688075124408518627487121784167968491244469699535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanH3_exact : hsum (-q11EdgeS005G024082P08AtanDown ^ 2) 3 3 = q11EdgeS005G024082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge8 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (-6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P08AtanH3 = N3.frac (144688075124408518627487121784167968491244469699535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b666ee4c6d0b90c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P08AtanH4 = N3.frac (13298127265104525922026527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_56ac607e51df7e08
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6305628488333304601 : Int) * (13298127265104525922026527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-83853050124324953953807820578636384693150727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH4) = N3.frac (-83853050124324953953807820578636384693150727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-83853050124324953953807820578636384693150727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144688075124408518627487121784167968491244469699535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH4)) = N3.frac (144688075124408518627487121784167968491244469699535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144688075124408518627487121784167968491244469699535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144688075124408518627487121784167968491244469699535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH4)) = q11EdgeS005G024082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P08AtanDown ^ 2) 3 2 q11EdgeS005G024082P08AtanH4 q11EdgeS005G024082P08AtanH3 q11EdgeS005G024082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8964294f16b5d73e : q11EdgeS005G024082P08AtanH2 = N3.frac (1224420454145178207502723387212534343915485068594706114000741498795270202093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanH2_exact : hsum (-q11EdgeS005G024082P08AtanDown ^ 2) 2 4 = q11EdgeS005G024082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge8 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (-6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P08AtanH2 = N3.frac (1224420454145178207502723387212534343915485068594706114000741498795270202093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8964294f16b5d73e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P08AtanH3 = N3.frac (144688075124408518627487121784167968491244469699535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b666ee4c6d0b90c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6305628488333304601 : Int) * (144688075124408518627487121784167968491244469699535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-912349248426579700356160461637510592254388019564795506319740103060535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH3) = N3.frac (-912349248426579700356160461637510592254388019564795506319740103060535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-912349248426579700356160461637510592254388019564795506319740103060535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224420454145178207502723387212534343915485068594706114000741498795270202093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH3)) = N3.frac (1224420454145178207502723387212534343915485068594706114000741498795270202093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224420454145178207502723387212534343915485068594706114000741498795270202093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224420454145178207502723387212534343915485068594706114000741498795270202093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH3)) = q11EdgeS005G024082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P08AtanDown ^ 2) 2 3 q11EdgeS005G024082P08AtanH3 q11EdgeS005G024082P08AtanH2 q11EdgeS005G024082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d9f4254f8880477 : q11EdgeS005G024082P08AtanH1 = N3.frac (2467057305748153789327886079580486175564229063207559382328306116767263816725514900038980430615015387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanH1_exact : hsum (-q11EdgeS005G024082P08AtanDown ^ 2) 1 5 = q11EdgeS005G024082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge8 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (-6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P08AtanH1 = N3.frac (2467057305748153789327886079580486175564229063207559382328306116767263816725514900038980430615015387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d9f4254f8880477
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P08AtanH2 = N3.frac (1224420454145178207502723387212534343915485068594706114000741498795270202093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8964294f16b5d73e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6305628488333304601 : Int) * (1224420454145178207502723387212534343915485068594706114000741498795270202093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7720740497355838363991045346516801894660114374566960526940267399966551124935237540779796729893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH2) = N3.frac (-7720740497355838363991045346516801894660114374566960526940267399966551124935237540779796729893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7720740497355838363991045346516801894660114374566960526940267399966551124935237540779796729893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467057305748153789327886079580486175564229063207559382328306116767263816725514900038980430615015387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH2)) = N3.frac (2467057305748153789327886079580486175564229063207559382328306116767263816725514900038980430615015387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467057305748153789327886079580486175564229063207559382328306116767263816725514900038980430615015387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467057305748153789327886079580486175564229063207559382328306116767263816725514900038980430615015387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH2)) = q11EdgeS005G024082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P08AtanDown ^ 2) 1 4 q11EdgeS005G024082P08AtanH2 q11EdgeS005G024082P08AtanH1 q11EdgeS005G024082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f5b03a27186b88a0 : q11EdgeS005G024082P08AtanH0 = N3.frac (8947480271224308786791521603398194684634585116152812620367818724363165227232644928401814699413493548329762792394825891652253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanH0_exact : hsum (-q11EdgeS005G024082P08AtanDown ^ 2) 0 6 = q11EdgeS005G024082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge8 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (-6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P08AtanH0 = N3.frac (8947480271224308786791521603398194684634585116152812620367818724363165227232644928401814699413493548329762792394825891652253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5b03a27186b88a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P08AtanH1 = N3.frac (2467057305748153789327886079580486175564229063207559382328306116767263816725514900038980430615015387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d9f4254f8880477
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6305628488333304601 : Int) * (2467057305748153789327886079580486175564229063207559382328306116767263816725514900038980430615015387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15556346829476366238327592241459917845456000446851590415946050178783055709810989906449702184037595641698490744172895587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH1) = N3.frac (-15556346829476366238327592241459917845456000446851590415946050178783055709810989906449702184037595641698490744172895587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15556346829476366238327592241459917845456000446851590415946050178783055709810989906449702184037595641698490744172895587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947480271224308786791521603398194684634585116152812620367818724363165227232644928401814699413493548329762792394825891652253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH1)) = N3.frac (8947480271224308786791521603398194684634585116152812620367818724363165227232644928401814699413493548329762792394825891652253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947480271224308786791521603398194684634585116152812620367818724363165227232644928401814699413493548329762792394825891652253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947480271224308786791521603398194684634585116152812620367818724363165227232644928401814699413493548329762792394825891652253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P08AtanDown ^ 2)) * q11EdgeS005G024082P08AtanH1)) = q11EdgeS005G024082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P08AtanDown ^ 2) 0 5 q11EdgeS005G024082P08AtanH1 q11EdgeS005G024082P08AtanH0 q11EdgeS005G024082P08AtanH1_exact hBridge33
theorem q11EdgeS005G024082P08AtanP0_exact : (q11EdgeS005G024082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G024082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6986f6c92bfd7136 : q11EdgeS005G024082P08AtanP1 = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanP1_exact : (q11EdgeS005G024082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G024082P08AtanP1 = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6986f6c92bfd7136
  have hBridge2 : q11EdgeS005G024082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge10 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6305628488333304601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P08AtanP0 * (q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6305628488333304601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6305628488333304601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P08AtanP0 * (q11EdgeS005G024082P08AtanDown ^ 2)) = q11EdgeS005G024082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08AtanDown ^ 2) 0 q11EdgeS005G024082P08AtanP0 q11EdgeS005G024082P08AtanP1 q11EdgeS005G024082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_97e0fd3a893e4d4c : q11EdgeS005G024082P08AtanP2 = N3.frac (39760950632880556118605238533047769201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanP2_exact : (q11EdgeS005G024082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G024082P08AtanP2 = N3.frac (39760950632880556118605238533047769201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97e0fd3a893e4d4c
  have hBridge2 : q11EdgeS005G024082P08AtanP1 = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6986f6c92bfd7136
  have hBridge3 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge10 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6305628488333304601 : Int) * (6305628488333304601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (39760950632880556118605238533047769201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P08AtanP1 * (q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (39760950632880556118605238533047769201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39760950632880556118605238533047769201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (39760950632880556118605238533047769201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P08AtanP1 * (q11EdgeS005G024082P08AtanDown ^ 2)) = q11EdgeS005G024082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08AtanDown ^ 2) 1 q11EdgeS005G024082P08AtanP1 q11EdgeS005G024082P08AtanP2 q11EdgeS005G024082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7217c33fea18512e : q11EdgeS005G024082P08AtanP3 = N3.frac (250717783033905771948832850157791170644441910115479393801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanP3_exact : (q11EdgeS005G024082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G024082P08AtanP3 = N3.frac (250717783033905771948832850157791170644441910115479393801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7217c33fea18512e
  have hBridge2 : q11EdgeS005G024082P08AtanP2 = N3.frac (39760950632880556118605238533047769201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_97e0fd3a893e4d4c
  have hBridge3 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge10 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39760950632880556118605238533047769201 : Int) * (6305628488333304601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (250717783033905771948832850157791170644441910115479393801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P08AtanP2 * (q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (250717783033905771948832850157791170644441910115479393801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250717783033905771948832850157791170644441910115479393801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (250717783033905771948832850157791170644441910115479393801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P08AtanP2 * (q11EdgeS005G024082P08AtanDown ^ 2)) = q11EdgeS005G024082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08AtanDown ^ 2) 2 q11EdgeS005G024082P08AtanP2 q11EdgeS005G024082P08AtanP3 q11EdgeS005G024082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1347bd4970128ad5 : q11EdgeS005G024082P08AtanP4 = N3.frac (1580933195230364696145912231096206026307997600458270859047273926162564178401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanP4_exact : (q11EdgeS005G024082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G024082P08AtanP4 = N3.frac (1580933195230364696145912231096206026307997600458270859047273926162564178401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1347bd4970128ad5
  have hBridge2 : q11EdgeS005G024082P08AtanP3 = N3.frac (250717783033905771948832850157791170644441910115479393801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7217c33fea18512e
  have hBridge3 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge10 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250717783033905771948832850157791170644441910115479393801 : Int) * (6305628488333304601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1580933195230364696145912231096206026307997600458270859047273926162564178401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P08AtanP3 * (q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (1580933195230364696145912231096206026307997600458270859047273926162564178401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1580933195230364696145912231096206026307997600458270859047273926162564178401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1580933195230364696145912231096206026307997600458270859047273926162564178401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P08AtanP3 * (q11EdgeS005G024082P08AtanDown ^ 2)) = q11EdgeS005G024082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08AtanDown ^ 2) 3 q11EdgeS005G024082P08AtanP3 q11EdgeS005G024082P08AtanP4 q11EdgeS005G024082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_433ca7a683fe65b2 : q11EdgeS005G024082P08AtanP5 = N3.frac (9968777393996385658491039777281275702171527873897697227358424393374952078550976802306838123001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanP5_exact : (q11EdgeS005G024082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G024082P08AtanP5 = N3.frac (9968777393996385658491039777281275702171527873897697227358424393374952078550976802306838123001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_433ca7a683fe65b2
  have hBridge2 : q11EdgeS005G024082P08AtanP4 = N3.frac (1580933195230364696145912231096206026307997600458270859047273926162564178401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1347bd4970128ad5
  have hBridge3 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge10 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1580933195230364696145912231096206026307997600458270859047273926162564178401 : Int) * (6305628488333304601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9968777393996385658491039777281275702171527873897697227358424393374952078550976802306838123001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P08AtanP4 * (q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (9968777393996385658491039777281275702171527873897697227358424393374952078550976802306838123001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9968777393996385658491039777281275702171527873897697227358424393374952078550976802306838123001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9968777393996385658491039777281275702171527873897697227358424393374952078550976802306838123001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P08AtanP4 * (q11EdgeS005G024082P08AtanDown ^ 2)) = q11EdgeS005G024082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08AtanDown ^ 2) 4 q11EdgeS005G024082P08AtanP4 q11EdgeS005G024082P08AtanP5 q11EdgeS005G024082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_292094419d1512fc : q11EdgeS005G024082P08AtanP6 = N3.frac (62859406729436648948979524629711465531636854086818667165999744130842722218568358530788696566852690212646437227601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanP6_exact : (q11EdgeS005G024082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G024082P08AtanP6 = N3.frac (62859406729436648948979524629711465531636854086818667165999744130842722218568358530788696566852690212646437227601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_292094419d1512fc
  have hBridge2 : q11EdgeS005G024082P08AtanP5 = N3.frac (9968777393996385658491039777281275702171527873897697227358424393374952078550976802306838123001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_433ca7a683fe65b2
  have hBridge3 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2511101051 : Int) * (2511101051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6305628488333304601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P08AtanDown ^ 2) = (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanDown) := pow_two q11EdgeS005G024082P08AtanDown
  have hBridge10 : (q11EdgeS005G024082P08AtanDown ^ 2) = N3.frac (6305628488333304601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9968777393996385658491039777281275702171527873897697227358424393374952078550976802306838123001 : Int) * (6305628488333304601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (62859406729436648948979524629711465531636854086818667165999744130842722218568358530788696566852690212646437227601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P08AtanP5 * (q11EdgeS005G024082P08AtanDown ^ 2)) = N3.frac (62859406729436648948979524629711465531636854086818667165999744130842722218568358530788696566852690212646437227601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62859406729436648948979524629711465531636854086818667165999744130842722218568358530788696566852690212646437227601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (62859406729436648948979524629711465531636854086818667165999744130842722218568358530788696566852690212646437227601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P08AtanP5 * (q11EdgeS005G024082P08AtanDown ^ 2)) = q11EdgeS005G024082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P08AtanDown ^ 2) 5 q11EdgeS005G024082P08AtanP5 q11EdgeS005G024082P08AtanP6 q11EdgeS005G024082P08AtanP5_exact hBridge19
def q11EdgeS005G024082P08AtanSeries : QI := ⟨((353108315203200118684361969194202373995079494567851242118783371712920004276152774231558176313773251450020414833842393809034959343130445099971579516944088620349 : Rat) / (45045 * 2 ^ 520)), ((353108315343819282133345839256787515086126234237450614399797645984879907600473515072617061712854682005887472398770574438999549722559234380847474814939278549699 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G024082P08AtanShifted : QI := ⟨((9522091155923610825411778363310518642946490895085710013907817167090210853043049270755110438125024985837462415852792220763455370981350120479146225700222833415550681127344232109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((9522091155937021313884106194136598659883434578749737232823467070465782819157799898663871012632466996620638590691022906078057340371527219411986284529789675307756749028210420051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G024082P08AtanPositive : QI := ⟨((13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G024082P08AtanValue : QI := ⟨((-1017060777889 : Rat) / 1099511627776), ((-1017060777887 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c0728805bbfe9d74 : q11EdgeS005G024082P08AtanSeries.lo = N3.frac (353108315203200118684361969194202373995079494567851242118783371712920004276152774231558176313773251450020414833842393809034959343130445099971579516944088620349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c5303b54645a1ac : q11EdgeS005G024082P08AtanSeries.hi = N3.frac (353108315343819282133345839256787515086126234237450614399797645984879907600473515072617061712854682005887472398770574438999549722559234380847474814939278549699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanSeries_exact : atser q11EdgeS005G024082P08AtanRatio = q11EdgeS005G024082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082P08AtanRatio q11EdgeS005G024082P08AtanDown q11EdgeS005G024082P08AtanUp q11EdgeS005G024082P08AtanH0 q11EdgeS005G024082P08AtanP6 q11EdgeS005G024082P08AtanSeries
    q11EdgeS005G024082P08AtanDown_exact q11EdgeS005G024082P08AtanUp_exact q11EdgeS005G024082P08AtanH0_exact q11EdgeS005G024082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P08AtanDown = N3.frac (2511101051) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P08AtanUp = N3.frac (627775263) (274877906944) := by simp only [q11EdgeS005G024082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P08AtanH0 = N3.frac (8947480271224308786791521603398194684634585116152812620367818724363165227232644928401814699413493548329762792394825891652253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f5b03a27186b88a0
  have hBridge7 : q11EdgeS005G024082P08AtanP6 = N3.frac (62859406729436648948979524629711465531636854086818667165999744130842722218568358530788696566852690212646437227601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_292094419d1512fc
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (2511101051 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G024082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2511101051 : Int) * (8947480271224308786791521603398194684634585116152812620367818724363165227232644928401814699413493548329762792394825891652253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (22468027112873126851260724816182411844088520236120284847611693605325823507790548501219616642004472732792586642563342103489984634817903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanH0) = N3.frac (22468027112873126851260724816182411844088520236120284847611693605325823507790548501219616642004472732792586642563342103489984634817903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2511101051 : Int) * (62859406729436648948979524629711465531636854086818667165999744130842722218568358530788696566852690212646437227601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (157846322303524841813700529675148846923243578047744000366961148952690241278748056822008311807943882155153882013634397308651 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanP6) = N3.frac (157846322303524841813700529675148846923243578047744000366961148952690241278748056822008311807943882155153882013634397308651) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (157846322303524841813700529675148846923243578047744000366961148952690241278748056822008311807943882155153882013634397308651 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (157846322303524841813700529675148846923243578047744000366961148952690241278748056822008311807943882155153882013634397308651 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanP6) / (13 : Rat)) = N3.frac (157846322303524841813700529675148846923243578047744000366961148952690241278748056822008311807943882155153882013634397308651) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((22468027112873126851260724816182411844088520236120284847611693605325823507790548501219616642004472732792586642563342103489984634817903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (157846322303524841813700529675148846923243578047744000366961148952690241278748056822008311807943882155153882013634397308651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (353108315203200118684361969194202373995079494567851242118783371712920004276152774231558176313773251450020414833842393809034959343130445099971579516944088620349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanH0) - ((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanP6) / (13 : Rat))) = N3.frac (353108315203200118684361969194202373995079494567851242118783371712920004276152774231558176313773251450020414833842393809034959343130445099971579516944088620349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((22468027112873126851260724816182411844088520236120284847611693605325823507790548501219616642004472732792586642563342103489984634817903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (157846322303524841813700529675148846923243578047744000366961148952690241278748056822008311807943882155153882013634397308651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (353108315203200118684361969194203467870093057995005011063454020494429182354148645097480719354535493593392476557876170326635788394233780316373934003317437571779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanH0) + ((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanP6) / (13 : Rat))) = N3.frac (353108315203200118684361969194203467870093057995005011063454020494429182354148645097480719354535493593392476557876170326635788394233780316373934003317437571779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((627775263 : Int) * 1099511627776 - (2511101051 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G024082P08AtanUp - q11EdgeS005G024082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((353108315203200118684361969194203467870093057995005011063454020494429182354148645097480719354535493593392476557876170326635788394233780316373934003317437571779 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (353108315343819282133345839256787515086126234237450614399797645984879907600473515072617061712854682005887472398770574438999549722559234380847474814939278549699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanH0) + ((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P08AtanUp - q11EdgeS005G024082P08AtanDown)) = N3.frac (353108315343819282133345839256787515086126234237450614399797645984879907600473515072617061712854682005887472398770574438999549722559234380847474814939278549699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G024082P08AtanSeries.lo = N3.frac (353108315203200118684361969194202373995079494567851242118783371712920004276152774231558176313773251450020414833842393809034959343130445099971579516944088620349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0728805bbfe9d74
  have hBridge52 : q11EdgeS005G024082P08AtanSeries.hi = N3.frac (353108315343819282133345839256787515086126234237450614399797645984879907600473515072617061712854682005887472398770574438999549722559234380847474814939278549699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c5303b54645a1ac
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (353108315203200118684361969194202373995079494567851242118783371712920004276152774231558176313773251450020414833842393809034959343130445099971579516944088620349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (353108315203200118684361969194202373995079494567851242118783371712920004276152774231558176313773251450020414833842393809034959343130445099971579516944088620349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanH0) - ((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanP6) / (13 : Rat))) = q11EdgeS005G024082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (353108315343819282133345839256787515086126234237450614399797645984879907600473515072617061712854682005887472398770574438999549722559234380847474814939278549699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (353108315343819282133345839256787515086126234237450614399797645984879907600473515072617061712854682005887472398770574438999549722559234380847474814939278549699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanH0) + ((q11EdgeS005G024082P08AtanDown * q11EdgeS005G024082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P08AtanUp - q11EdgeS005G024082P08AtanDown)) = q11EdgeS005G024082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_45ef3fd94e3bdc3b : q11EdgeS005G024082P08AtanShifted.lo = N3.frac (9522091155923610825411778363310518642946490895085710013907817167090210853043049270755110438125024985837462415852792220763455370981350120479146225700222833415550681127344232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2e80a021e0671c9 : q11EdgeS005G024082P08AtanShifted.hi = N3.frac (9522091155937021313884106194136598659883434578749737232823467070465782819157799898663871012632466996620638590691022906078057340371527219411986284529789675307756749028210420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanShifted_exact : atanS q11EdgeS005G024082P08AtanReduced = q11EdgeS005G024082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082P08AtanReduced q11EdgeS005G024082P08AtanRatio q11EdgeS005G024082P08AtanIndex q11EdgeS005G024082P08AtanSeries q11EdgeS005G024082P08AtanShifted
    q11EdgeS005G024082P08AtanIndex_exact q11EdgeS005G024082P08AtanRatio_exact q11EdgeS005G024082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P08AtanSeries.lo = N3.frac (353108315203200118684361969194202373995079494567851242118783371712920004276152774231558176313773251450020414833842393809034959343130445099971579516944088620349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0728805bbfe9d74
  have hBridge9 : q11EdgeS005G024082P08AtanSeries.hi = N3.frac (353108315343819282133345839256787515086126234237450614399797645984879907600473515072617061712854682005887472398770574438999549722559234380847474814939278549699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c5303b54645a1ac
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (353108315203200118684361969194202373995079494567851242118783371712920004276152774231558176313773251450020414833842393809034959343130445099971579516944088620349 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9522091155923610825411778363310518642946490895085710013907817167090210853043049270755110438125024985837462415852792220763455370981350120479146225700222833415550681127344232109 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G024082P08AtanSeries.lo) = N3.frac (9522091155923610825411778363310518642946490895085710013907817167090210853043049270755110438125024985837462415852792220763455370981350120479146225700222833415550681127344232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (353108315343819282133345839256787515086126234237450614399797645984879907600473515072617061712854682005887472398770574438999549722559234380847474814939278549699 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (9522091155937021313884106194136598659883434578749737232823467070465782819157799898663871012632466996620638590691022906078057340371527219411986284529789675307756749028210420051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G024082P08AtanSeries.hi) = N3.frac (9522091155937021313884106194136598659883434578749737232823467070465782819157799898663871012632466996620638590691022906078057340371527219411986284529789675307756749028210420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082P08AtanShifted.lo = N3.frac (9522091155923610825411778363310518642946490895085710013907817167090210853043049270755110438125024985837462415852792220763455370981350120479146225700222833415550681127344232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45ef3fd94e3bdc3b
  have hBridge21 : q11EdgeS005G024082P08AtanShifted.hi = N3.frac (9522091155937021313884106194136598659883434578749737232823467070465782819157799898663871012632466996620638590691022906078057340371527219411986284529789675307756749028210420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e80a021e0671c9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (9522091155923610825411778363310518642946490895085710013907817167090210853043049270755110438125024985837462415852792220763455370981350120479146225700222833415550681127344232109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9522091155923610825411778363310518642946490895085710013907817167090210853043049270755110438125024985837462415852792220763455370981350120479146225700222833415550681127344232109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G024082P08AtanSeries.lo) = q11EdgeS005G024082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (9522091155937021313884106194136598659883434578749737232823467070465782819157799898663871012632466996620638590691022906078057340371527219411986284529789675307756749028210420051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (9522091155937021313884106194136598659883434578749737232823467070465782819157799898663871012632466996620638590691022906078057340371527219411986284529789675307756749028210420051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G024082P08AtanSeries.hi) = q11EdgeS005G024082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ac23593281530dbe : q11EdgeS005G024082P08AtanPositive.lo = N3.frac (13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8884b23ff7139c5e : q11EdgeS005G024082P08AtanPositive.hi = N3.frac (13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P08AtanPositive_exact : atanP q11EdgeS005G024082P08AtanMagnitude = q11EdgeS005G024082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082P08AtanMagnitude q11EdgeS005G024082P08AtanReduced q11EdgeS005G024082P08AtanShifted q11EdgeS005G024082P08AtanPositive
    q11EdgeS005G024082P08AtanReduced_exact q11EdgeS005G024082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P08AtanMagnitude = N3.frac (37994341360240510046881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 28631571051950000000000 < (37994341360240510046881 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G024082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G024082P08AtanShifted.lo = N3.frac (9522091155923610825411778363310518642946490895085710013907817167090210853043049270755110438125024985837462415852792220763455370981350120479146225700222833415550681127344232109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45ef3fd94e3bdc3b
  have hBridge24 : q11EdgeS005G024082P08AtanShifted.hi = N3.frac (9522091155937021313884106194136598659883434578749737232823467070465782819157799898663871012632466996620638590691022906078057340371527219411986284529789675307756749028210420051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e80a021e0671c9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9522091155937021313884106194136598659883434578749737232823467070465782819157799898663871012632466996620638590691022906078057340371527219411986284529789675307756749028210420051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082P08AtanShifted.hi) = N3.frac (13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (9522091155923610825411778363310518642946490895085710013907817167090210853043049270755110438125024985837462415852792220763455370981350120479146225700222833415550681127344232109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082P08AtanShifted.lo) = N3.frac (13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G024082P08AtanPositive.lo = N3.frac (13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac23593281530dbe
  have hBridge46 : q11EdgeS005G024082P08AtanPositive.hi = N3.frac (13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8884b23ff7139c5e
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082P08AtanShifted.hi) = q11EdgeS005G024082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082P08AtanShifted.lo) = q11EdgeS005G024082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G024082P08AtanValue_exact : atanI q11EdgeS005G024082P08AtanArgument = q11EdgeS005G024082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082P08AtanArgument q11EdgeS005G024082P08AtanMagnitude q11EdgeS005G024082P08AtanPositive q11EdgeS005G024082P08AtanValue
    q11EdgeS005G024082P08AtanMagnitude_exact q11EdgeS005G024082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P08AtanArgument = N3.frac (-37994341360240510046881) (28631571051950000000000) := by simp only [q11EdgeS005G024082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-37994341360240510046881 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P08AtanPositive.lo = N3.frac (13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac23593281530dbe
  have hBridge10 : q11EdgeS005G024082P08AtanPositive.hi = N3.frac (13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8884b23ff7139c5e
  have hBridge11 : (-q11EdgeS005G024082P08AtanPositive.hi) = N3.frac (-13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1017060777889 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (-13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4151544321547616389187210279647920031753774242588525149152369038529297325195891168744637554787518583526769462906312691903046518572316241988495466613208299222387123960848318464 rfl
  have hInt14 : (-13639281822536886104634915204521220669250313983793016145885764480064411227862789811691440683004386648311572860799471050026204689821644946627262641938946814492977830367433501011 : Int) * 1099511627776 < ((-1017060777889 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10593443671720554664287202709712000349406089853812460195075116929059737360708965363727052576094516692359399605746281647957972613538624511020222885913135892777612876039151681535 rfl
  have hBridge15 : (rdn (-q11EdgeS005G024082P08AtanPositive.hi)) = N3.frac (-1017060777889) 1099511627776 := root129_rdn_cert (-1017060777889 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G024082P08AtanPositive.lo) = N3.frac (-13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1017060777887 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (-13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4151544418821330889282499891332881657956118644818265383901066504011853842890558252142310573450538981624700144431023345565754987355707613124313091778541179056981350771029180415 rfl
  have hInt19 : (-13639281822523475616088862433728799797045998235182189325064315256206834335026901753944734935067420354866038235306830188332171875088204875995117487448825268835728170703935592109 : Int) * 1099511627776 ≤ (-1017060777887 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10593443574446840164191913098027038723203745451582719960326419463577180843014298280329379557431496294261468924221570994295264144755233139884405260747803012943018649228970819584 rfl
  have hBridge20 : (rup (-q11EdgeS005G024082P08AtanPositive.lo)) = N3.frac (-1017060777887) 1099511627776 := root129_rup_cert (-1017060777887 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P08AtanValue.lo = N3.frac (-1017060777889) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G024082P08AtanValue.hi = N3.frac (-1017060777887) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1017060777889 : Int) * 1099511627776 = (-1017060777889 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G024082P08AtanPositive.hi)) = q11EdgeS005G024082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1017060777887 : Int) * 1099511627776 = (-1017060777887 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G024082P08AtanPositive.lo)) = q11EdgeS005G024082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G024082P08 : EV := ⟨⟨((36254949349 : Rat) / 1099511627776), ((36254949353 : Rat) / 1099511627776)⟩, ⟨((149238145071 : Rat) / 549755813888), ((298476290143 : Rat) / 1099511627776)⟩, ⟨((-1017060777889 : Rat) / 1099511627776), ((-1017060777887 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G024082P08AtU_exact : edge q11EdgeS005G024082P08U q11EdgeS005G024082Y = q11EdgeS005G024082P08 := by
  refine q11Edge082_exact q11EdgeS005G024082P08U q11EdgeS005G024082Y q11EdgeS005G024082P08LogArgument q11EdgeS005G024082P08AtanArgument q11EdgeS005G024082P08LogValue q11EdgeS005G024082P08AtanValue q11EdgeS005G024082P08
    q11EdgeS005G024082P08LogArgument_exact q11EdgeS005G024082P08AtanArgument_exact q11EdgeS005G024082P08LogValue_exact q11EdgeS005G024082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P08U = N3.frac (-37994341360240510046881) (36264348921754399405000) := by simp only [q11EdgeS005G024082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-37994341360240510046881 : Int) * 1 < (0 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G024082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082P08LogValue.lo = N3.frac (149238145071) (274877906944) := by simp only [q11EdgeS005G024082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082P08LogValue.hi = N3.frac (298476290143) (549755813888) := by simp only [q11EdgeS005G024082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (149238145071 : Int) * (549755813888 : Int) = (149238145071 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.lo) = N3.frac (149238145071) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (298476290143 : Int) * (1099511627776 : Int) = (298476290143 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.hi) = N3.frac (298476290143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082P08AtanValue.lo = N3.frac (-1017060777889) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082P08AtanValue.hi = N3.frac (-1017060777887) (1099511627776) := by simp only [q11EdgeS005G024082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((298476290143 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-801035337633 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.hi) - (1 : Rat)) = N3.frac (-801035337633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-37994341360240510046881 : Int) * (-801035337633 : Int) * (39873073313195010147480795873280000 : Int) = (30434810059643713447487450493572673 : Int) * 36264348921754399405000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.hi) - (1 : Rat))) = N3.frac (30434810059643713447487450493572673) (39873073313195010147480795873280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (-1017060777889 : Int) * (62301677051867203355438743552 : Int) = (-45500074884813189109896171875 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082P08AtanValue.lo) = N3.frac (-45500074884813189109896171875) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (39873073313195010147480795873280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((30434810059643713447487450493572673 : Int) * 62301677051867203355438743552 + (-45500074884813189109896171875 : Int) * 39873073313195010147480795873280000) * (39873073313195010147480795873280000 : Int) = (1314762133363272417153900493572673 : Int) * 39873073313195010147480795873280000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P08AtanValue.lo)) = N3.frac (1314762133363272417153900493572673) (39873073313195010147480795873280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((149238145071 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-400517668817 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.lo) - (1 : Rat)) = N3.frac (-400517668817) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-37994341360240510046881 : Int) * (-400517668817 : Int) * (19936536656597505073740397936640000 : Int) = (15217405029840853894423845501809777 : Int) * 36264348921754399405000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.lo) - (1 : Rat))) = N3.frac (15217405029840853894423845501809777) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (-1017060777887 : Int) * (62301677051867203355438743552 : Int) = (-45500074884723715450358828125 : Int) * 7252869784350879881 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082P08AtanValue.hi) = N3.frac (-45500074884723715450358828125) (62301677051867203355438743552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (62301677051867203355438743552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((15217405029840853894423845501809777 : Int) * 62301677051867203355438743552 + (-45500074884723715450358828125 : Int) * 19936536656597505073740397936640000) * (19936536656597505073740397936640000 : Int) = (657381066729264950309020501809777 : Int) * 19936536656597505073740397936640000 * 62301677051867203355438743552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P08AtanValue.hi)) = N3.frac (657381066729264950309020501809777) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (39873073313195010147480795873280000 : Nat) := by decide +kernel
  have hInt79 : (36254949349 : Int) * 39873073313195010147480795873280000 ≤ (1314762133363272417153900493572673 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1314762133363272417153900493572673 : Int) * 1099511627776 < ((36254949349 : Int)+1) * 39873073313195010147480795873280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P08AtanValue.lo))) = N3.frac (36254949349) 1099511627776 := root129_rdn_cert (36254949349 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (19936536656597505073740397936640000 : Nat) := by decide +kernel
  have hInt83 : ((36254949353 : Int)-1) * 19936536656597505073740397936640000 < (657381066729264950309020501809777 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (657381066729264950309020501809777 : Int) * 1099511627776 ≤ (36254949353 : Int) * 19936536656597505073740397936640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P08AtanValue.hi))) = N3.frac (36254949353) 1099511627776 := root129_rup_cert (36254949353 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082P08.g.lo = N3.frac (36254949349) (1099511627776) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (36254949349 : Int) * 1099511627776 = (36254949349 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P08AtanValue.lo))) = q11EdgeS005G024082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082P08.g.hi = N3.frac (36254949353) (1099511627776) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (36254949353 : Int) * 1099511627776 = (36254949353 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P08AtanValue.hi))) = q11EdgeS005G024082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082P08.l.lo = N3.frac (149238145071) (549755813888) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (149238145071 : Int) * 549755813888 = (149238145071 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.lo) = q11EdgeS005G024082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082P08.l.hi = N3.frac (298476290143) (1099511627776) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (298476290143 : Int) * 1099511627776 = (298476290143 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P08LogValue.hi) = q11EdgeS005G024082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082P08.a.lo = N3.frac (-1017060777889) (1099511627776) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1017060777889 : Int) * 1099511627776 = (-1017060777889 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082P08AtanValue.lo = q11EdgeS005G024082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082P08.a.hi = N3.frac (-1017060777887) (1099511627776) := by simp only [q11EdgeS005G024082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1017060777887 : Int) * 1099511627776 = (-1017060777887 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082P08AtanValue.hi = q11EdgeS005G024082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082P08_exact : edge (q11EdgeS005G024082X - pinnedEdge 8) q11EdgeS005G024082Y = q11EdgeS005G024082P08 := by
  rw [q11EdgeS005G024082P08U_exact]
  exact q11EdgeS005G024082P08AtU_exact

end Li2Lean.P0.Q11Data
end
