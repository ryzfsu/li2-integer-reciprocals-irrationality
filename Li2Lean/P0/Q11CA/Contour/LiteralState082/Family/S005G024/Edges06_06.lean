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

def q11EdgeS005G024082P06U : Rat := ((-28928254129801910195631 : Rat) / 36264348921754399405000)
def q11EdgeS005G024082P06LogArgument : Rat := ((1656610747901262502096144906982654948691488161 : Rat) / 1315103002718749470738998702472264354025000000)
def q11EdgeS005G024082P06AtanArgument : Rat := ((-28928254129801910195631 : Rat) / 28631571051950000000000)
theorem q11EdgeS005G024082P06U_exact : q11EdgeS005G024082X - pinnedEdge 6 = q11EdgeS005G024082P06U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 32 - (32 : Int) * 36264348921754399405000) * (36264348921754399405000 : Int) = (-28928254129801910195631 : Int) * 36264348921754399405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X - pinnedEdge 6) = N3.frac (-28928254129801910195631) (36264348921754399405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082P06U = N3.frac (-28928254129801910195631) (36264348921754399405000) := by simp only [q11EdgeS005G024082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-28928254129801910195631 : Int) * 36264348921754399405000 = (-28928254129801910195631 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X - pinnedEdge 6) = q11EdgeS005G024082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082P06LogArgument_exact : q11EdgeS005G024082P06U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082P06LogArgument := by
  have hBridge1 : q11EdgeS005G024082P06U = N3.frac (-28928254129801910195631) (36264348921754399405000) := by simp only [q11EdgeS005G024082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-28928254129801910195631 : Int) * (-28928254129801910195631 : Int) * (1315103002718749470738998702472264354025000000 : Int) = (836843886998401272497342406982654948691488161 : Int) * 36264348921754399405000 * 36264348921754399405000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P06U * q11EdgeS005G024082P06U) = N3.frac (836843886998401272497342406982654948691488161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06U ^ 2) = (q11EdgeS005G024082P06U * q11EdgeS005G024082P06U) := pow_two q11EdgeS005G024082P06U
  have hBridge8 : (q11EdgeS005G024082P06U ^ 2) = N3.frac (836843886998401272497342406982654948691488161) (1315103002718749470738998702472264354025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((836843886998401272497342406982654948691488161 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 1315103002718749470738998702472264354025000000) * (1315103002718749470738998702472264354025000000 : Int) = (1656610747901262502096144906982654948691488161 : Int) * 1315103002718749470738998702472264354025000000 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082P06U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (1656610747901262502096144906982654948691488161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082P06LogArgument = N3.frac (1656610747901262502096144906982654948691488161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1656610747901262502096144906982654948691488161 : Int) * 1315103002718749470738998702472264354025000000 = (1656610747901262502096144906982654948691488161 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082P06U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082P06AtanArgument_exact : q11EdgeS005G024082P06U / q11EdgeS005G024082Y = q11EdgeS005G024082P06AtanArgument := by
  have hBridge1 : q11EdgeS005G024082P06U = N3.frac (-28928254129801910195631) (36264348921754399405000) := by simp only [q11EdgeS005G024082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-28928254129801910195631 : Int) * 7252869784350879881 * (28631571051950000000000 : Int) = (-28928254129801910195631 : Int) * 36264348921754399405000 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P06U / q11EdgeS005G024082Y) = N3.frac (-28928254129801910195631) (28631571051950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082P06AtanArgument = N3.frac (-28928254129801910195631) (28631571051950000000000) := by simp only [q11EdgeS005G024082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-28928254129801910195631 : Int) * 28631571051950000000000 = (-28928254129801910195631 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P06U / q11EdgeS005G024082Y) = q11EdgeS005G024082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082P06LogK : Int := 0
def q11EdgeS005G024082P06LogDown : Rat := ((692517155025 : Rat) / 549755813888)
def q11EdgeS005G024082P06LogUp : Rat := ((1385034310051 : Rat) / 1099511627776)
def q11EdgeS005G024082P06LogY : Rat := ((142761341137 : Rat) / 1242272968913)
theorem q11EdgeS005G024082P06LogK_exact : logRed q11EdgeS005G024082P06LogArgument = q11EdgeS005G024082P06LogK := by
  have hBridge1 : q11EdgeS005G024082P06LogArgument = N3.frac (1656610747901262502096144906982654948691488161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1315103002718749470738998702472264354025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (646204933284909333943151402923588713196961441 : Int) * 1656610747901262502096144906982654948691488161 + (-814012313570498693923780193810293683375444625 : Int) * 1315103002718749470738998702472264354025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082P06LogArgument.num = (1656610747901262502096144906982654948691488161 : Int) ∧ q11EdgeS005G024082P06LogArgument.den = (1315103002718749470738998702472264354025000000 : Nat) := N3.canonical hInt2 (646204933284909333943151402923588713196961441) (-814012313570498693923780193810293683375444625) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1656610747901262502096144906982654948691488161 := by decide +kernel
  have hInt6 : (1656610747901262502096144906982654948691488161 : Nat) < 2 ^ (150 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1656610747901262502096144906982654948691488161 = 150 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1656610747901262502096144906982654948691488161 : Int) * 1 * (2630206005437498941477997404944528708050000000 : Int) = (1656610747901262502096144906982654948691488161 : Int) * 1315103002718749470738998702472264354025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P06LogArgument / pow2z (1 : Int)) = N3.frac (1656610747901262502096144906982654948691488161) (2630206005437498941477997404944528708050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1656610747901262502096144906982654948691488161 : Int) * 3 ≤ (4 : Int) * 2630206005437498941477997404944528708050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2630206005437498941477997404944528708050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (1656610747901262502096144906982654948691488161 : Int) * 3 < (2 : Int) * 2630206005437498941477997404944528708050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G024082P06LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 149 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1656610747901262502096144906982654948691488161 : Int) - (Nat.log2 1315103002718749470738998702472264354025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G024082P06LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G024082P06LogDown_exact : rdn (q11EdgeS005G024082P06LogArgument / pow2z q11EdgeS005G024082P06LogK) = q11EdgeS005G024082P06LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P06LogArgument = N3.frac (1656610747901262502096144906982654948691488161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1656610747901262502096144906982654948691488161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (1656610747901262502096144906982654948691488161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P06LogArgument / pow2z q11EdgeS005G024082P06LogK) = N3.frac (1656610747901262502096144906982654948691488161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1315103002718749470738998702472264354025000000 : Nat) := by decide +kernel
  have hInt17 : (1385034310050 : Int) * 1315103002718749470738998702472264354025000000 ≤ (1656610747901262502096144906982654948691488161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1656610747901262502096144906982654948691488161 : Int) * 1099511627776 < ((1385034310050 : Int)+1) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082P06LogArgument / pow2z q11EdgeS005G024082P06LogK)) = N3.frac (1385034310050) 1099511627776 := root129_rdn_cert (1385034310050 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P06LogDown = N3.frac (692517155025) (549755813888) := by simp only [q11EdgeS005G024082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1385034310050 : Int) * 549755813888 = (692517155025 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082P06LogArgument / pow2z q11EdgeS005G024082P06LogK)) = q11EdgeS005G024082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P06LogUp_exact : rup (q11EdgeS005G024082P06LogArgument / pow2z q11EdgeS005G024082P06LogK) = q11EdgeS005G024082P06LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P06LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082P06LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P06LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P06LogArgument = N3.frac (1656610747901262502096144906982654948691488161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315103002718749470738998702472264354025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1656610747901262502096144906982654948691488161 : Int) * 1 * (1315103002718749470738998702472264354025000000 : Int) = (1656610747901262502096144906982654948691488161 : Int) * 1315103002718749470738998702472264354025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P06LogArgument / pow2z q11EdgeS005G024082P06LogK) = N3.frac (1656610747901262502096144906982654948691488161) (1315103002718749470738998702472264354025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1315103002718749470738998702472264354025000000 : Nat) := by decide +kernel
  have hInt17 : ((1385034310051 : Int)-1) * 1315103002718749470738998702472264354025000000 < (1656610747901262502096144906982654948691488161 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1656610747901262502096144906982654948691488161 : Int) * 1099511627776 ≤ (1385034310051 : Int) * 1315103002718749470738998702472264354025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082P06LogArgument / pow2z q11EdgeS005G024082P06LogK)) = N3.frac (1385034310051) 1099511627776 := root129_rup_cert (1385034310051 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P06LogUp = N3.frac (1385034310051) (1099511627776) := by simp only [q11EdgeS005G024082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1385034310051 : Int) * 1099511627776 = (1385034310051 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082P06LogArgument / pow2z q11EdgeS005G024082P06LogK)) = q11EdgeS005G024082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P06LogY_exact : logCoordinate q11EdgeS005G024082P06LogDown = q11EdgeS005G024082P06LogY := by
  have hBridge1 : q11EdgeS005G024082P06LogDown = N3.frac (692517155025) (549755813888) := by simp only [q11EdgeS005G024082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((692517155025 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (142761341137 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082P06LogDown - (1 : Rat)) = N3.frac (142761341137) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((692517155025 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1242272968913 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P06LogDown + (1 : Rat)) = N3.frac (1242272968913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (142761341137 : Int) * 549755813888 * (1242272968913 : Int) = (142761341137 : Int) * 549755813888 * (1242272968913 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082P06LogDown - (1 : Rat)) / (q11EdgeS005G024082P06LogDown + (1 : Rat))) = N3.frac (142761341137) (1242272968913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082P06LogDown = ((q11EdgeS005G024082P06LogDown - (1 : Rat)) / (q11EdgeS005G024082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082P06LogDown = N3.frac (142761341137) (1242272968913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (142761341137 : Int) * 1242272968913 = (142761341137 : Int) * 1242272968913 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082P06LogDown = q11EdgeS005G024082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082P06LogH0 : Rat := ((30464668524168035536239623289365738927630194113973286733816318440812792096611838614349070737453306640351620312058694953632492 : Rat) / 30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785)
def q11EdgeS005G024082P06LogH1 : Rat := ((6603566358354468222488941544583920863789963060358862919622315223566507233311168150289516568787829603 : Rat) / 19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265)
def q11EdgeS005G024082P06LogH2 : Rat := ((2571314318163389134027675664386744920758005522414921679229750026674872752992 : Rat) / 12735190654416535402569756296848256332772088487546776583555881395586890926185)
def q11EdgeS005G024082P06LogH3 : Rat := ((238226042715115884369437814230780030158020295439279 : Rat) / 1650446214847670028487164600309229531073027735600373)
def q11EdgeS005G024082P06LogH4 : Rat := ((17159090626920228104492180 : Rat) / 152780970799900026975755331)
def q11EdgeS005G024082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P06LogP1 : Rat := ((20380800523234888452769 : Rat) / 1543242129291919464401569)
def q11EdgeS005G024082P06LogP2 : Rat := ((415377029967891502931137364581618214743767361 : Rat) / 2381596269621457472564451082697300910639289661761)
def q11EdgeS005G024082P06LogP3 : Rat := ((8465716389709357084031121013922643071156080705538561302211372272609 : Rat) / 3675379698244310361491993159263566041204065941571941293955521326287703009)
def q11EdgeS005G024082P06LogP4 : Rat := ((172538077024946635700575221627900693718565067996509409353807143623279892825816395288904321 : Rat) / 5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121)
def q11EdgeS005G024082P06LogP5 : Rat := ((3516464130507973878889502210229259382102870612021925038285045098654344770745074315640960077842443519712968514849 : Rat) / 8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849)
def q11EdgeS005G024082P06LogP6 : Rat := ((71668353990993631105374210179879568130742198710332700155397872232680731832237831719028942756042220247370138875420682191463893411666881 : Rat) / 13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081)
theorem q11EdgeS005G024082P06LogH6_exact : hsum (q11EdgeS005G024082P06LogY ^ 2) 6 0 = q11EdgeS005G024082P06LogH6 := by
  have hBridge1 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge8 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082P06LogH5_exact : hsum (q11EdgeS005G024082P06LogY ^ 2) 5 1 = q11EdgeS005G024082P06LogH5 := by
  have hBridge1 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge8 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P06LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P06LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20380800523234888452769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1543242129291919464401569 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH6)) = q11EdgeS005G024082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 5 0 q11EdgeS005G024082P06LogH6 q11EdgeS005G024082P06LogH5 q11EdgeS005G024082P06LogH6_exact hBridge32
theorem q11EdgeS005G024082P06LogH4_exact : hsum (q11EdgeS005G024082P06LogY ^ 2) 4 2 = q11EdgeS005G024082P06LogH4 := by
  have hBridge1 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge8 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P06LogH4 = N3.frac (17159090626920228104492180) (152780970799900026975755331) := by simp only [q11EdgeS005G024082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P06LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P06LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (16975663422211114108417259 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20380800523234888452769 : Int) * (1 : Int) * (16975663422211114108417259 : Int) = (20380800523234888452769 : Int) * 1543242129291919464401569 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH5) = N3.frac (20380800523234888452769) (16975663422211114108417259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (16975663422211114108417259 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (152780970799900026975755331 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 16975663422211114108417259 + (20380800523234888452769 : Int) * 9) * (152780970799900026975755331 : Int) = (17159090626920228104492180 : Int) * 9 * 16975663422211114108417259 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH5)) = N3.frac (17159090626920228104492180) (152780970799900026975755331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152780970799900026975755331 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (152780970799900026975755331 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (17159090626920228104492180 : Int) * 152780970799900026975755331 = (17159090626920228104492180 : Int) * 152780970799900026975755331 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH5)) = q11EdgeS005G024082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 4 1 q11EdgeS005G024082P06LogH5 q11EdgeS005G024082P06LogH4 q11EdgeS005G024082P06LogH5_exact hBridge32
theorem q11EdgeS005G024082P06LogH3_exact : hsum (q11EdgeS005G024082P06LogY ^ 2) 3 3 = q11EdgeS005G024082P06LogH3 := by
  have hBridge1 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge8 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P06LogH3 = N3.frac (238226042715115884369437814230780030158020295439279) (1650446214847670028487164600309229531073027735600373) := by simp only [q11EdgeS005G024082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P06LogH4 = N3.frac (17159090626920228104492180) (152780970799900026975755331) := by simp only [q11EdgeS005G024082P06LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (152780970799900026975755331 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (235778030692524289783880657187032790153289676514339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20380800523234888452769 : Int) * (17159090626920228104492180 : Int) * (235778030692524289783880657187032790153289676514339 : Int) = (349716003227370655079593863392462857818659846420 : Int) * 1543242129291919464401569 * 152780970799900026975755331 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH4) = N3.frac (349716003227370655079593863392462857818659846420) (235778030692524289783880657187032790153289676514339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (235778030692524289783880657187032790153289676514339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1650446214847670028487164600309229531073027735600373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 235778030692524289783880657187032790153289676514339 + (349716003227370655079593863392462857818659846420 : Int) * 7) * (1650446214847670028487164600309229531073027735600373 : Int) = (238226042715115884369437814230780030158020295439279 : Int) * 7 * 235778030692524289783880657187032790153289676514339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH4)) = N3.frac (238226042715115884369437814230780030158020295439279) (1650446214847670028487164600309229531073027735600373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1650446214847670028487164600309229531073027735600373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1650446214847670028487164600309229531073027735600373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (238226042715115884369437814230780030158020295439279 : Int) * 1650446214847670028487164600309229531073027735600373 = (238226042715115884369437814230780030158020295439279 : Int) * 1650446214847670028487164600309229531073027735600373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH4)) = q11EdgeS005G024082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 3 2 q11EdgeS005G024082P06LogH4 q11EdgeS005G024082P06LogH3 q11EdgeS005G024082P06LogH4_exact hBridge32
theorem q11EdgeS005G024082P06LogH2_exact : hsum (q11EdgeS005G024082P06LogY ^ 2) 2 4 = q11EdgeS005G024082P06LogH2 := by
  have hBridge1 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge8 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P06LogH2 = N3.frac (2571314318163389134027675664386744920758005522414921679229750026674872752992) (12735190654416535402569756296848256332772088487546776583555881395586890926185) := by simp only [q11EdgeS005G024082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P06LogH3 = N3.frac (238226042715115884369437814230780030158020295439279) (1650446214847670028487164600309229531073027735600373) := by simp only [q11EdgeS005G024082P06LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1650446214847670028487164600309229531073027735600373 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2547038130883307080513951259369651266554417697509355316711176279117378185237 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20380800523234888452769 : Int) * (238226042715115884369437814230780030158020295439279 : Int) * (2547038130883307080513951259369651266554417697509355316711176279117378185237 : Int) = (4855237456016410702744881003418730840717564981113272503714749511498913551 : Int) * 1543242129291919464401569 * 1650446214847670028487164600309229531073027735600373 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH3) = N3.frac (4855237456016410702744881003418730840717564981113272503714749511498913551) (2547038130883307080513951259369651266554417697509355316711176279117378185237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2547038130883307080513951259369651266554417697509355316711176279117378185237 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (12735190654416535402569756296848256332772088487546776583555881395586890926185 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2547038130883307080513951259369651266554417697509355316711176279117378185237 + (4855237456016410702744881003418730840717564981113272503714749511498913551 : Int) * 5) * (12735190654416535402569756296848256332772088487546776583555881395586890926185 : Int) = (2571314318163389134027675664386744920758005522414921679229750026674872752992 : Int) * 5 * 2547038130883307080513951259369651266554417697509355316711176279117378185237 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH3)) = N3.frac (2571314318163389134027675664386744920758005522414921679229750026674872752992) (12735190654416535402569756296848256332772088487546776583555881395586890926185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12735190654416535402569756296848256332772088487546776583555881395586890926185 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (12735190654416535402569756296848256332772088487546776583555881395586890926185 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2571314318163389134027675664386744920758005522414921679229750026674872752992 : Int) * 12735190654416535402569756296848256332772088487546776583555881395586890926185 = (2571314318163389134027675664386744920758005522414921679229750026674872752992 : Int) * 12735190654416535402569756296848256332772088487546776583555881395586890926185 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH3)) = q11EdgeS005G024082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 2 3 q11EdgeS005G024082P06LogH3 q11EdgeS005G024082P06LogH2 q11EdgeS005G024082P06LogH3_exact hBridge32
theorem q11EdgeS005G024082P06LogH1_exact : hsum (q11EdgeS005G024082P06LogY ^ 2) 1 5 = q11EdgeS005G024082P06LogH1 := by
  have hBridge1 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge8 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P06LogH1 = N3.frac (6603566358354468222488941544583920863789963060358862919622315223566507233311168150289516568787829603) (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265) := by simp only [q11EdgeS005G024082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P06LogH2 = N3.frac (2571314318163389134027675664386744920758005522414921679229750026674872752992) (12735190654416535402569756296848256332772088487546776583555881395586890926185) := by simp only [q11EdgeS005G024082P06LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12735190654416535402569756296848256332772088487546776583555881395586890926185 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20380800523234888452769 : Int) * (2571314318163389134027675664386744920758005522414921679229750026674872752992 : Int) * (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 : Int) = (52405444201025761704019943944640770861285509137340041410880126082487101862578100753576246395434848 : Int) * 1543242129291919464401569 * 12735190654416535402569756296848256332772088487546776583555881395586890926185 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH2) = N3.frac (52405444201025761704019943944640770861285509137340041410880126082487101862578100753576246395434848) (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 + (52405444201025761704019943944640770861285509137340041410880126082487101862578100753576246395434848 : Int) * 3) * (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 : Int) = (6603566358354468222488941544583920863789963060358862919622315223566507233311168150289516568787829603 : Int) * 3 * 19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH2)) = N3.frac (6603566358354468222488941544583920863789963060358862919622315223566507233311168150289516568787829603) (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6603566358354468222488941544583920863789963060358862919622315223566507233311168150289516568787829603 : Int) * 19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 = (6603566358354468222488941544583920863789963060358862919622315223566507233311168150289516568787829603 : Int) * 19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH2)) = q11EdgeS005G024082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 1 4 q11EdgeS005G024082P06LogH2 q11EdgeS005G024082P06LogH1 q11EdgeS005G024082P06LogH2_exact hBridge32
theorem q11EdgeS005G024082P06LogH0_exact : hsum (q11EdgeS005G024082P06LogY ^ 2) 0 6 = q11EdgeS005G024082P06LogH0 := by
  have hBridge1 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge8 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P06LogH0 = N3.frac (30464668524168035536239623289365738927630194113973286733816318440812792096611838614349070737453306640351620312058694953632492) (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785) := by simp only [q11EdgeS005G024082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P06LogH1 = N3.frac (6603566358354468222488941544583920863789963060358862919622315223566507233311168150289516568787829603) (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265) := by simp only [q11EdgeS005G024082P06LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (20380800523234888452769 : Int) * (6603566358354468222488941544583920863789963060358862919622315223566507233311168150289516568787829603 : Int) * (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 : Int) = (134585968691567052852960801031210607287740893106283756380563146540021384178660670069163429070117659255100845422286285520707 : Int) * 1543242129291919464401569 * 19653482742460327382354764801917840278786032653664568634634305292452060394345770148607820967177184265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH1) = N3.frac (134585968691567052852960801031210607287740893106283756380563146540021384178660670069163429070117659255100845422286285520707) (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 + (134585968691567052852960801031210607287740893106283756380563146540021384178660670069163429070117659255100845422286285520707 : Int) * 1) * (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 : Int) = (30464668524168035536239623289365738927630194113973286733816318440812792096611838614349070737453306640351620312058694953632492 : Int) * 1 * 30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH1)) = N3.frac (30464668524168035536239623289365738927630194113973286733816318440812792096611838614349070737453306640351620312058694953632492) (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (30464668524168035536239623289365738927630194113973286733816318440812792096611838614349070737453306640351620312058694953632492 : Int) * 30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 = (30464668524168035536239623289365738927630194113973286733816318440812792096611838614349070737453306640351620312058694953632492 : Int) * 30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P06LogY ^ 2) * q11EdgeS005G024082P06LogH1)) = q11EdgeS005G024082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 0 5 q11EdgeS005G024082P06LogH1 q11EdgeS005G024082P06LogH0 q11EdgeS005G024082P06LogH1_exact hBridge32
theorem q11EdgeS005G024082P06LogP0_exact : (q11EdgeS005G024082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P06LogP0 := by
  have hBridge1 : q11EdgeS005G024082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082P06LogP1_exact : (q11EdgeS005G024082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P06LogP1 := by
  have hBridge1 : q11EdgeS005G024082P06LogP1 = N3.frac (20380800523234888452769) (1543242129291919464401569) := by simp only [q11EdgeS005G024082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P06LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P06LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge10 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (20380800523234888452769 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1 * 1543242129291919464401569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P06LogP0 * (q11EdgeS005G024082P06LogY ^ 2)) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20380800523234888452769 : Int) * 1543242129291919464401569 = (20380800523234888452769 : Int) * 1543242129291919464401569 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P06LogP0 * (q11EdgeS005G024082P06LogY ^ 2)) = q11EdgeS005G024082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 0 q11EdgeS005G024082P06LogP0 q11EdgeS005G024082P06LogP1 q11EdgeS005G024082P06LogP0_exact hBridge19
theorem q11EdgeS005G024082P06LogP2_exact : (q11EdgeS005G024082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P06LogP2 := by
  have hBridge1 : q11EdgeS005G024082P06LogP2 = N3.frac (415377029967891502931137364581618214743767361) (2381596269621457472564451082697300910639289661761) := by simp only [q11EdgeS005G024082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P06LogP1 = N3.frac (20380800523234888452769) (1543242129291919464401569) := by simp only [q11EdgeS005G024082P06LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge10 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge9.trans hBridge8
  have hInt11 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2381596269621457472564451082697300910639289661761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (20380800523234888452769 : Int) * (20380800523234888452769 : Int) * (2381596269621457472564451082697300910639289661761 : Int) = (415377029967891502931137364581618214743767361 : Int) * 1543242129291919464401569 * 1543242129291919464401569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P06LogP1 * (q11EdgeS005G024082P06LogY ^ 2)) = N3.frac (415377029967891502931137364581618214743767361) (2381596269621457472564451082697300910639289661761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2381596269621457472564451082697300910639289661761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2381596269621457472564451082697300910639289661761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (415377029967891502931137364581618214743767361 : Int) * 2381596269621457472564451082697300910639289661761 = (415377029967891502931137364581618214743767361 : Int) * 2381596269621457472564451082697300910639289661761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P06LogP1 * (q11EdgeS005G024082P06LogY ^ 2)) = q11EdgeS005G024082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 1 q11EdgeS005G024082P06LogP1 q11EdgeS005G024082P06LogP2 q11EdgeS005G024082P06LogP1_exact hBridge19
theorem q11EdgeS005G024082P06LogP3_exact : (q11EdgeS005G024082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P06LogP3 := by
  have hBridge1 : q11EdgeS005G024082P06LogP3 = N3.frac (8465716389709357084031121013922643071156080705538561302211372272609) (3675379698244310361491993159263566041204065941571941293955521326287703009) := by simp only [q11EdgeS005G024082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P06LogP2 = N3.frac (415377029967891502931137364581618214743767361) (2381596269621457472564451082697300910639289661761) := by simp only [q11EdgeS005G024082P06LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge10 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge9.trans hBridge8
  have hInt11 : (2381596269621457472564451082697300910639289661761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3675379698244310361491993159263566041204065941571941293955521326287703009 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (415377029967891502931137364581618214743767361 : Int) * (20380800523234888452769 : Int) * (3675379698244310361491993159263566041204065941571941293955521326287703009 : Int) = (8465716389709357084031121013922643071156080705538561302211372272609 : Int) * 2381596269621457472564451082697300910639289661761 * 1543242129291919464401569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P06LogP2 * (q11EdgeS005G024082P06LogY ^ 2)) = N3.frac (8465716389709357084031121013922643071156080705538561302211372272609) (3675379698244310361491993159263566041204065941571941293955521326287703009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3675379698244310361491993159263566041204065941571941293955521326287703009 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3675379698244310361491993159263566041204065941571941293955521326287703009 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8465716389709357084031121013922643071156080705538561302211372272609 : Int) * 3675379698244310361491993159263566041204065941571941293955521326287703009 = (8465716389709357084031121013922643071156080705538561302211372272609 : Int) * 3675379698244310361491993159263566041204065941571941293955521326287703009 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P06LogP2 * (q11EdgeS005G024082P06LogY ^ 2)) = q11EdgeS005G024082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 2 q11EdgeS005G024082P06LogP2 q11EdgeS005G024082P06LogP3 q11EdgeS005G024082P06LogP2_exact hBridge19
theorem q11EdgeS005G024082P06LogP4_exact : (q11EdgeS005G024082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P06LogP4 := by
  have hBridge1 : q11EdgeS005G024082P06LogP4 = N3.frac (172538077024946635700575221627900693718565067996509409353807143623279892825816395288904321) (5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121) := by simp only [q11EdgeS005G024082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P06LogP3 = N3.frac (8465716389709357084031121013922643071156080705538561302211372272609) (3675379698244310361491993159263566041204065941571941293955521326287703009) := by simp only [q11EdgeS005G024082P06LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge10 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge9.trans hBridge8
  have hInt11 : (3675379698244310361491993159263566041204065941571941293955521326287703009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8465716389709357084031121013922643071156080705538561302211372272609 : Int) * (20380800523234888452769 : Int) * (5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121 : Int) = (172538077024946635700575221627900693718565067996509409353807143623279892825816395288904321 : Int) * 3675379698244310361491993159263566041204065941571941293955521326287703009 * 1543242129291919464401569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P06LogP3 * (q11EdgeS005G024082P06LogY ^ 2)) = N3.frac (172538077024946635700575221627900693718565067996509409353807143623279892825816395288904321) (5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (172538077024946635700575221627900693718565067996509409353807143623279892825816395288904321 : Int) * 5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121 = (172538077024946635700575221627900693718565067996509409353807143623279892825816395288904321 : Int) * 5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P06LogP3 * (q11EdgeS005G024082P06LogY ^ 2)) = q11EdgeS005G024082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 3 q11EdgeS005G024082P06LogP3 q11EdgeS005G024082P06LogP4 q11EdgeS005G024082P06LogP3_exact hBridge19
theorem q11EdgeS005G024082P06LogP5_exact : (q11EdgeS005G024082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P06LogP5 := by
  have hBridge1 : q11EdgeS005G024082P06LogP5 = N3.frac (3516464130507973878889502210229259382102870612021925038285045098654344770745074315640960077842443519712968514849) (8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849) := by simp only [q11EdgeS005G024082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P06LogP4 = N3.frac (172538077024946635700575221627900693718565067996509409353807143623279892825816395288904321) (5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121) := by simp only [q11EdgeS005G024082P06LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge10 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge9.trans hBridge8
  have hInt11 : (5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (172538077024946635700575221627900693718565067996509409353807143623279892825816395288904321 : Int) * (20380800523234888452769 : Int) * (8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849 : Int) = (3516464130507973878889502210229259382102870612021925038285045098654344770745074315640960077842443519712968514849 : Int) * 5672000791474841957389542511376000080457729481577076085031545538947203577011766276654493785621121 * 1543242129291919464401569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P06LogP4 * (q11EdgeS005G024082P06LogY ^ 2)) = N3.frac (3516464130507973878889502210229259382102870612021925038285045098654344770745074315640960077842443519712968514849) (8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3516464130507973878889502210229259382102870612021925038285045098654344770745074315640960077842443519712968514849 : Int) * 8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849 = (3516464130507973878889502210229259382102870612021925038285045098654344770745074315640960077842443519712968514849 : Int) * 8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P06LogP4 * (q11EdgeS005G024082P06LogY ^ 2)) = q11EdgeS005G024082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 4 q11EdgeS005G024082P06LogP4 q11EdgeS005G024082P06LogP5 q11EdgeS005G024082P06LogP4_exact hBridge19
theorem q11EdgeS005G024082P06LogP6_exact : (q11EdgeS005G024082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P06LogP6 := by
  have hBridge1 : q11EdgeS005G024082P06LogP6 = N3.frac (71668353990993631105374210179879568130742198710332700155397872232680731832237831719028942756042220247370138875420682191463893411666881) (13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081) := by simp only [q11EdgeS005G024082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P06LogP5 = N3.frac (3516464130507973878889502210229259382102870612021925038285045098654344770745074315640960077842443519712968514849) (8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849) := by simp only [q11EdgeS005G024082P06LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge10 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge9.trans hBridge8
  have hInt11 : (8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3516464130507973878889502210229259382102870612021925038285045098654344770745074315640960077842443519712968514849 : Int) * (20380800523234888452769 : Int) * (13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081 : Int) = (71668353990993631105374210179879568130742198710332700155397872232680731832237831719028942756042220247370138875420682191463893411666881 : Int) * 8753270578781087585392976187109531982782814782356999416287375265302386929995145149864331113530501870446325964397231938849 * 1543242129291919464401569 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P06LogP5 * (q11EdgeS005G024082P06LogY ^ 2)) = N3.frac (71668353990993631105374210179879568130742198710332700155397872232680731832237831719028942756042220247370138875420682191463893411666881) (13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (71668353990993631105374210179879568130742198710332700155397872232680731832237831719028942756042220247370138875420682191463893411666881 : Int) * 13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081 = (71668353990993631105374210179879568130742198710332700155397872232680731832237831719028942756042220247370138875420682191463893411666881 : Int) * 13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P06LogP5 * (q11EdgeS005G024082P06LogY ^ 2)) = q11EdgeS005G024082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06LogY ^ 2) 5 q11EdgeS005G024082P06LogP5 q11EdgeS005G024082P06LogP6 q11EdgeS005G024082P06LogP5_exact hBridge19
def q11EdgeS005G024082P06LogPositive : QI := ⟨((253831940979 : Rat) / 1099511627776), ((253831940983 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P06LogPositive_exact : logPos q11EdgeS005G024082P06LogArgument q11EdgeS005G024082P06LogK = q11EdgeS005G024082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082P06LogArgument q11EdgeS005G024082P06LogK q11EdgeS005G024082P06LogDown q11EdgeS005G024082P06LogUp q11EdgeS005G024082P06LogY q11EdgeS005G024082P06LogH0 q11EdgeS005G024082P06LogP6 q11EdgeS005G024082P06LogPositive
    q11EdgeS005G024082P06LogDown_exact q11EdgeS005G024082P06LogUp_exact q11EdgeS005G024082P06LogY_exact q11EdgeS005G024082P06LogH0_exact q11EdgeS005G024082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P06LogDown = N3.frac (692517155025) (549755813888) := by simp only [q11EdgeS005G024082P06LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P06LogUp = N3.frac (1385034310051) (1099511627776) := by simp only [q11EdgeS005G024082P06LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P06LogY = N3.frac (142761341137) (1242272968913) := by simp only [q11EdgeS005G024082P06LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082P06LogH0 = N3.frac (30464668524168035536239623289365738927630194113973286733816318440812792096611838614349070737453306640351620312058694953632492) (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785) := by simp only [q11EdgeS005G024082P06LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P06LogP6 = N3.frac (71668353990993631105374210179879568130742198710332700155397872232680731832237831719028942756042220247370138875420682191463893411666881) (13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081) := by simp only [q11EdgeS005G024082P06LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (692517155025 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1242272968913 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1242272968913 ≤ (142761341137 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G024082P06LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (142761341137 : Int) * (30464668524168035536239623289365738927630194113973286733816318440812792096611838614349070737453306640351620312058694953632492 : Int) * (37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705 : Int) = (4349176935804379250300243586589512319407494696886469845911467950826298956057860154295877070748515671891905037000509745042548587739423404 : Int) * 1242272968913 * 30330082555476468483386662488334528320342453220867002977435755294272770712433177944279907308383188981096519466636408668111785 := by decide +kernel
  have hBridge21 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0) = N3.frac (4349176935804379250300243586589512319407494696886469845911467950826298956057860154295877070748515671891905037000509745042548587739423404) (37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (4349176935804379250300243586589512319407494696886469845911467950826298956057860154295877070748515671891905037000509745042548587739423404 : Int) * (37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705 : Int) = (8698353871608758500600487173179024638814989393772939691822935901652597912115720308591754141497031343783810074001019490085097175478846808 : Int) * 1 * 37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0)) = N3.frac (8698353871608758500600487173179024638814989393772939691822935901652597912115720308591754141497031343783810074001019490085097175478846808) (37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (16781139958034660696255728521904651881790003454167142636483066934438342923394230898273212561897795633190297347310517021513126051865706637921395005772110583953 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (142761341137 : Int) * (71668353990993631105374210179879568130742198710332700155397872232680731832237831719028942756042220247370138875420682191463893411666881 : Int) * (16781139958034660696255728521904651881790003454167142636483066934438342923394230898273212561897795633190297347310517021513126051865706637921395005772110583953 : Int) = (10231470332835517195828662013531725159489120447087248053651088549773673797108920148157490031171788372709696923100997554720837636761182374245783697 : Int) * 1242272968913 * 13508415926266437889337112846956730891787792769523491585714130355834436790640517349177656920647568067052287096125381440925512271390512889387654081 := by decide +kernel
  have hBridge31 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) = N3.frac (10231470332835517195828662013531725159489120447087248053651088549773673797108920148157490031171788372709696923100997554720837636761182374245783697) (16781139958034660696255728521904651881790003454167142636483066934438342923394230898273212561897795633190297347310517021513126051865706637921395005772110583953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1242272968913 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (142761341137 : Int) * (142761341137 : Int) * (1543242129291919464401569 : Int) = (20380800523234888452769 : Int) * 1242272968913 * 1242272968913 := by decide +kernel
  have hBridge36 : (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) = N3.frac (20380800523234888452769) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G024082P06LogY ^ 2) = (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogY) := pow_two q11EdgeS005G024082P06LogY
  have hBridge38 : (q11EdgeS005G024082P06LogY ^ 2) = N3.frac (20380800523234888452769) (1543242129291919464401569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1543242129291919464401569 - (20380800523234888452769 : Int) * 1) * (1543242129291919464401569 : Int) = (1522861328768684575948800 : Int) * 1 * 1543242129291919464401569 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2)) = N3.frac (1522861328768684575948800) (1543242129291919464401569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (16781139958034660696255728521904651881790003454167142636483066934438342923394230898273212561897795633190297347310517021513126051865706637921395005772110583953 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1543242129291919464401569 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (16559520123048613886979613813475970639164748045748141967947006496498245632290646169069622753827528526532866566113934994723872549838526427206820196270053785600 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1522861328768684575948800 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (10231470332835517195828662013531725159489120447087248053651088549773673797108920148157490031171788372709696923100997554720837636761182374245783697 : Int) * 1543242129291919464401569 * (16559520123048613886979613813475970639164748045748141967947006496498245632290646169069622753827528526532866566113934994723872549838526427206820196270053785600 : Int) = (10231470332835517195828662013531725159489120447087248053651088549773673797108920148157490031171788372709696923100997554720837636761182374245783697 : Int) * 16781139958034660696255728521904651881790003454167142636483066934438342923394230898273212561897795633190297347310517021513126051865706637921395005772110583953 * (1522861328768684575948800 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2))) = N3.frac (10231470332835517195828662013531725159489120447087248053651088549773673797108920148157490031171788372709696923100997554720837636761182374245783697) (16559520123048613886979613813475970639164748045748141967947006496498245632290646169069622753827528526532866566113934994723872549838526427206820196270053785600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (16559520123048613886979613813475970639164748045748141967947006496498245632290646169069622753827528526532866566113934994723872549838526427206820196270053785600 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (8279760061524306943489806906737985319582374022874070983973503248249122816145323084534811376913764263266433283056967497361936274919263213603410098135026892800 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (10231470332835517195828662013531725159489120447087248053651088549773673797108920148157490031171788372709696923100997554720837636761182374245783697 : Int) * (8279760061524306943489806906737985319582374022874070983973503248249122816145323084534811376913764263266433283056967497361936274919263213603410098135026892800 : Int) = (10231470332835517195828662013531725159489120447087248053651088549773673797108920148157490031171788372709696923100997554720837636761182374245783697 : Int) * 1 * 16559520123048613886979613813475970639164748045748141967947006496498245632290646169069622753827528526532866566113934994723872549838526427206820196270053785600 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2)))) = N3.frac (10231470332835517195828662013531725159489120447087248053651088549773673797108920148157490031171788372709696923100997554720837636761182374245783697) (8279760061524306943489806906737985319582374022874070983973503248249122816145323084534811376913764263266433283056967497361936274919263213603410098135026892800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G024082P06LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G024082P06LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G024082P06LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G024082P06LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1385034310051 : Int) * 549755813888 - (692517155025 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G024082P06LogUp - q11EdgeS005G024082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1385034310050 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (692517155025 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1385034310050 : Int) = (1 : Int) * 1099511627776 * (692517155025 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G024082P06LogUp - q11EdgeS005G024082P06LogDown) / q11EdgeS005G024082P06LogDown) = N3.frac (1) (1385034310050) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (8279760061524306943489806906737985319582374022874070983973503248249122816145323084534811376913764263266433283056967497361936274919263213603410098135026892800 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((8698353871608758500600487173179024638814989393772939691822935901652597912115720308591754141497031343783810074001019490085097175478846808 : Int) * 8279760061524306943489806906737985319582374022874070983973503248249122816145323084534811376913764263266433283056967497361936274919263213603410098135026892800 - (10231470332835517195828662013531725159489120447087248053651088549773673797108920148157490031171788372709696923100997554720837636761182374245783697 : Int) * 37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705) * (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) = (441546224498248061149979260250713186944485080748866715598153133645302008195343738887106280679568482129640293082687096398135173970649906982536133677946439013673 : Int) * 37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705 * 8279760061524306943489806906737985319582374022874070983973503248249122816145323084534811376913764263266433283056967497361936274919263213603410098135026892800 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2))))) = N3.frac (441546224498248061149979260250713186944485080748866715598153133645302008195343738887106280679568482129640293082687096398135173970649906982536133677946439013673) (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G024082P06LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((441546224498248061149979260250713186944485080748866715598153133645302008195343738887106280679568482129640293082687096398135173970649906982536133677946439013673 : Int) * 1 + (0 : Int) * 1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800) * (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) = (441546224498248061149979260250713186944485080748866715598153133645302008195343738887106280679568482129640293082687096398135173970649906982536133677946439013673 : Int) * 1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2))))) + ((q11EdgeS005G024082P06LogK : Rat) * L2.lo)) = N3.frac (441546224498248061149979260250713186944485080748866715598153133645302008195343738887106280679568482129640293082687096398135173970649906982536133677946439013673) (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (8279760061524306943489806906737985319582374022874070983973503248249122816145323084534811376913764263266433283056967497361936274919263213603410098135026892800 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((8698353871608758500600487173179024638814989393772939691822935901652597912115720308591754141497031343783810074001019490085097175478846808 : Int) * 8279760061524306943489806906737985319582374022874070983973503248249122816145323084534811376913764263266433283056967497361936274919263213603410098135026892800 + (10231470332835517195828662013531725159489120447087248053651088549773673797108920148157490031171788372709696923100997554720837636761182374245783697 : Int) * 37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705) * (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) = (441546224502975000443749269195186028794736737772550689244707442246088811105339176181370601788017242524041659310878976376607834840930933970719799934847991081687 : Int) * 37678241703568142530165223626329622725241298495560271112695526477136792858188878126964230537877630829405520672029310646035195221713939705 * 8279760061524306943489806906737985319582374022874070983973503248249122816145323084534811376913764263266433283056967497361936274919263213603410098135026892800 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2))))) = N3.frac (441546224502975000443749269195186028794736737772550689244707442246088811105339176181370601788017242524041659310878976376607834840930933970719799934847991081687) (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1385034310050 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((441546224502975000443749269195186028794736737772550689244707442246088811105339176181370601788017242524041659310878976376607834840930933970719799934847991081687 : Int) * 1385034310050 + (1 : Int) * 1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800) * (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) = (441546224504355922605990195050541986801790495674382623288415221366096668740537508913481514618705166627909298040796911876624627000317778092680220970370473323223 : Int) * 1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 * 1385034310050 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2))))) + ((q11EdgeS005G024082P06LogUp - q11EdgeS005G024082P06LogDown) / q11EdgeS005G024082P06LogDown)) = N3.frac (441546224504355922605990195050541986801790495674382623288415221366096668740537508913481514618705166627909298040796911876624627000317778092680220970370473323223) (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G024082P06LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((441546224504355922605990195050541986801790495674382623288415221366096668740537508913481514618705166627909298040796911876624627000317778092680220970370473323223 : Int) * 1 + (0 : Int) * 1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800) * (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Int) = (441546224504355922605990195050541986801790495674382623288415221366096668740537508913481514618705166627909298040796911876624627000317778092680220970370473323223 : Int) * 1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2))))) + ((q11EdgeS005G024082P06LogUp - q11EdgeS005G024082P06LogDown) / q11EdgeS005G024082P06LogDown)) + ((q11EdgeS005G024082P06LogK : Rat) * L2.hi)) = N3.frac (441546224504355922605990195050541986801790495674382623288415221366096668740537508913481514618705166627909298040796911876624627000317778092680220970370473323223) (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Nat) := by decide +kernel
  have hInt113 : (253831940979 : Int) * 1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 ≤ (441546224498248061149979260250713186944485080748866715598153133645302008195343738887106280679568482129640293082687096398135173970649906982536133677946439013673 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (441546224498248061149979260250713186944485080748866715598153133645302008195343738887106280679568482129640293082687096398135173970649906982536133677946439013673 : Int) * 1099511627776 < ((253831940979 : Int)+1) * 1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2))))) + ((q11EdgeS005G024082P06LogK : Rat) * L2.lo))) = N3.frac (253831940979) 1099511627776 := root129_rdn_cert (253831940979 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 : Nat) := by decide +kernel
  have hInt117 : ((253831940983 : Int)-1) * 1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 < (441546224504355922605990195050541986801790495674382623288415221366096668740537508913481514618705166627909298040796911876624627000317778092680220970370473323223 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (441546224504355922605990195050541986801790495674382623288415221366096668740537508913481514618705166627909298040796911876624627000317778092680220970370473323223 : Int) * 1099511627776 ≤ (253831940983 : Int) * 1912624574212114903946145395456474608823528399283910397297879250345547370529569632527541428067079544814546088386159491890607279506349802342387732669191212236800 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2))))) + ((q11EdgeS005G024082P06LogUp - q11EdgeS005G024082P06LogDown) / q11EdgeS005G024082P06LogDown)) + ((q11EdgeS005G024082P06LogK : Rat) * L2.hi))) = N3.frac (253831940983) 1099511627776 := root129_rup_cert (253831940983 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G024082P06LogPositive.lo = N3.frac (253831940979) (1099511627776) := by simp only [q11EdgeS005G024082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G024082P06LogPositive.hi = N3.frac (253831940983) (1099511627776) := by simp only [q11EdgeS005G024082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (253831940979 : Int) * 1099511627776 = (253831940979 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0)) - ((2 : Rat) * ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2))))) + ((q11EdgeS005G024082P06LogK : Rat) * L2.lo))) = q11EdgeS005G024082P06LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (253831940983 : Int) * 1099511627776 = (253831940983 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogH0)) + ((2 : Rat) * ((q11EdgeS005G024082P06LogY * q11EdgeS005G024082P06LogP6) / ((1 : Rat) - (q11EdgeS005G024082P06LogY ^ 2))))) + ((q11EdgeS005G024082P06LogUp - q11EdgeS005G024082P06LogDown) / q11EdgeS005G024082P06LogDown)) + ((q11EdgeS005G024082P06LogK : Rat) * L2.hi))) = q11EdgeS005G024082P06LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G024082P06LogValue : QI := ⟨((253831940979 : Rat) / 1099511627776), ((253831940983 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P06LogValue_exact : logI q11EdgeS005G024082P06LogArgument = q11EdgeS005G024082P06LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082P06LogArgument q11EdgeS005G024082P06LogK q11EdgeS005G024082P06LogPositive q11EdgeS005G024082P06LogValue q11EdgeS005G024082P06LogK_exact q11EdgeS005G024082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P06LogArgument = N3.frac (1656610747901262502096144906982654948691488161) (1315103002718749470738998702472264354025000000) := by simp only [q11EdgeS005G024082P06LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1315103002718749470738998702472264354025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1315103002718749470738998702472264354025000000 < (1656610747901262502096144906982654948691488161 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P06LogPositive.lo = N3.frac (253831940979) (1099511627776) := by simp only [q11EdgeS005G024082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082P06LogPositive.hi = N3.frac (253831940983) (1099511627776) := by simp only [q11EdgeS005G024082P06LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082P06LogValue.lo = N3.frac (253831940979) (1099511627776) := by simp only [q11EdgeS005G024082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082P06LogValue.hi = N3.frac (253831940983) (1099511627776) := by simp only [q11EdgeS005G024082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (253831940979 : Int) * 1099511627776 = (253831940979 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P06LogPositive.lo = q11EdgeS005G024082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (253831940983 : Int) * 1099511627776 = (253831940983 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082P06LogPositive.hi = q11EdgeS005G024082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082P06AtanMagnitude : Rat := ((28928254129801910195631 : Rat) / 28631571051950000000000)
def q11EdgeS005G024082P06AtanReduced : Rat := ((28631571051950000000000 : Rat) / 28928254129801910195631)
def q11EdgeS005G024082P06AtanRatio : Rat := ((27741521818394269413107 : Rat) / 201607729675057640782524)
def q11EdgeS005G024082P06AtanDown : Rat := ((75647213181 : Rat) / 549755813888)
def q11EdgeS005G024082P06AtanUp : Rat := ((151294426363 : Rat) / 1099511627776)
def q11EdgeS005G024082P06AtanIndex : Nat := 3
theorem q11EdgeS005G024082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082P06AtanArgument = q11EdgeS005G024082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082P06AtanArgument = N3.frac (-28928254129801910195631) (28631571051950000000000) := by simp only [q11EdgeS005G024082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-28928254129801910195631 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P06AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G024082P06AtanArgument) = N3.frac (28928254129801910195631) (28631571051950000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-28928254129801910195631) (28631571051950000000000))
  have hBridge8 : q11EdgeS005G024082P06AtanMagnitude = N3.frac (28928254129801910195631) (28631571051950000000000) := by simp only [q11EdgeS005G024082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (28928254129801910195631 : Int) * 28631571051950000000000 = (28928254129801910195631 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G024082P06AtanArgument) = q11EdgeS005G024082P06AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G024082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082P06AtanMagnitude = q11EdgeS005G024082P06AtanReduced := by
  have hBridge1 : q11EdgeS005G024082P06AtanMagnitude = N3.frac (28928254129801910195631) (28631571051950000000000) := by simp only [q11EdgeS005G024082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 28631571051950000000000 < (28928254129801910195631 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (28631571051950000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (28928254129801910195631 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (28928254129801910195631 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 28631571051950000000000 * (28928254129801910195631 : Int) = (28631571051950000000000 : Int) * 1 * (28928254129801910195631 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G024082P06AtanMagnitude) = N3.frac (28631571051950000000000) (28928254129801910195631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G024082P06AtanReduced = N3.frac (28631571051950000000000) (28928254129801910195631) := by simp only [q11EdgeS005G024082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (28928254129801910195631 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (28928254129801910195631 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (28631571051950000000000 : Int) * 28928254129801910195631 = (28631571051950000000000 : Int) * 28928254129801910195631 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G024082P06AtanMagnitude) = q11EdgeS005G024082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G024082P06AtanIndex_exact : atIdx q11EdgeS005G024082P06AtanReduced = q11EdgeS005G024082P06AtanIndex := by
  have hBridge1 : q11EdgeS005G024082P06AtanReduced = N3.frac (28631571051950000000000) (28928254129801910195631) := by simp only [q11EdgeS005G024082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (28928254129801910195631 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 28928254129801910195631 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (28928254129801910195631 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 28928254129801910195631 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (28928254129801910195631 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 28928254129801910195631 ≤ (28631571051950000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G024082P06AtanIndex]
theorem q11EdgeS005G024082P06AtanRatio_exact : (q11EdgeS005G024082P06AtanReduced - (q11EdgeS005G024082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082P06AtanReduced * ((q11EdgeS005G024082P06AtanIndex : Rat) / 4)) = q11EdgeS005G024082P06AtanRatio := by
  have hBridge1 : q11EdgeS005G024082P06AtanReduced = N3.frac (28631571051950000000000) (28928254129801910195631) := by simp only [q11EdgeS005G024082P06AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G024082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G024082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G024082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28928254129801910195631 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (115713016519207640782524 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((28631571051950000000000 : Int) * 4 - (3 : Int) * 28928254129801910195631) * (115713016519207640782524 : Int) = (27741521818394269413107 : Int) * 28928254129801910195631 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P06AtanReduced - ((q11EdgeS005G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (27741521818394269413107) (115713016519207640782524) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28928254129801910195631 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9642751376600636731877 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (28631571051950000000000 : Int) * (3 : Int) * (9642751376600636731877 : Int) = (7157892762987500000000 : Int) * 28928254129801910195631 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P06AtanReduced * ((q11EdgeS005G024082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (7157892762987500000000) (9642751376600636731877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (9642751376600636731877 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9642751376600636731877 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 9642751376600636731877 + (7157892762987500000000 : Int) * 1) * (9642751376600636731877 : Int) = (16800644139588136731877 : Int) * 1 * 9642751376600636731877 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082P06AtanReduced * ((q11EdgeS005G024082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16800644139588136731877) (9642751376600636731877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (115713016519207640782524 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9642751376600636731877 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (201607729675057640782524 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16800644139588136731877 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (27741521818394269413107 : Int) * 9642751376600636731877 * (201607729675057640782524 : Int) = (27741521818394269413107 : Int) * 115713016519207640782524 * (16800644139588136731877 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082P06AtanReduced - ((q11EdgeS005G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P06AtanReduced * ((q11EdgeS005G024082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27741521818394269413107) (201607729675057640782524) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082P06AtanRatio = N3.frac (27741521818394269413107) (201607729675057640782524) := by simp only [q11EdgeS005G024082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (201607729675057640782524 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (201607729675057640782524 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (27741521818394269413107 : Int) * 201607729675057640782524 = (27741521818394269413107 : Int) * 201607729675057640782524 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082P06AtanReduced - ((q11EdgeS005G024082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P06AtanReduced * ((q11EdgeS005G024082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082P06AtanDown_exact : rdn q11EdgeS005G024082P06AtanRatio = q11EdgeS005G024082P06AtanDown := by
  have hBridge1 : q11EdgeS005G024082P06AtanRatio = N3.frac (27741521818394269413107) (201607729675057640782524) := by simp only [q11EdgeS005G024082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (201607729675057640782524 : Nat) := by decide +kernel
  have hInt3 : (151294426362 : Int) * 201607729675057640782524 ≤ (27741521818394269413107 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (27741521818394269413107 : Int) * 1099511627776 < ((151294426362 : Int)+1) * 201607729675057640782524 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082P06AtanRatio) = N3.frac (151294426362) 1099511627776 := root129_rdn_cert (151294426362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (151294426362 : Int) * 549755813888 = (75647213181 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082P06AtanRatio) = q11EdgeS005G024082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082P06AtanUp_exact : rup q11EdgeS005G024082P06AtanRatio = q11EdgeS005G024082P06AtanUp := by
  have hBridge1 : q11EdgeS005G024082P06AtanRatio = N3.frac (27741521818394269413107) (201607729675057640782524) := by simp only [q11EdgeS005G024082P06AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (201607729675057640782524 : Nat) := by decide +kernel
  have hInt3 : ((151294426363 : Int)-1) * 201607729675057640782524 < (27741521818394269413107 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (27741521818394269413107 : Int) * 1099511627776 ≤ (151294426363 : Int) * 201607729675057640782524 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082P06AtanRatio) = N3.frac (151294426363) 1099511627776 := root129_rup_cert (151294426363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P06AtanUp = N3.frac (151294426363) (1099511627776) := by simp only [q11EdgeS005G024082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (151294426363 : Int) * 1099511627776 = (151294426363 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082P06AtanRatio) = q11EdgeS005G024082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082P06AtanH0 : Rat := ((964806607010010672478595953120762879435880097476811214777978997776724931063006795146558710856698116501028195292158750693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS005G024082P06AtanH1 : Rat := ((3176317041380254659151181427234886342747744297214535060805204611717831090720958055723194457827081 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS005G024082P06AtanH2 : Rat := ((2097405355232923492838115107293073143767863660527207331141935527920835413 : Rat) / (385 * 2 ^ 234))
def q11EdgeS005G024082P06AtanH3 : Rat := ((990214602376214742909376596910944559954031374391 : Rat) / (77 * 2 ^ 156))
def q11EdgeS005G024082P06AtanH4 : Rat := ((3273043496181765289193135 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G024082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P06AtanP1 : Rat := ((5722500862051660138761 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G024082P06AtanP2 : Rat := ((32747016116181993421184392993900805774615121 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G024082P06AtanP3 : Rat := ((187394827954471064898176683046212096646762079493720629242228805081 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G024082P06AtanP4 : Rat := ((1072367064513483208449095707963248752677985342499937296253835264212074254173395681844641 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G024082P06AtanP5 : Rat := ((6136621451114215902327968653444115023398546894130961305901992541617864965542894740125269076859194362504229801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G024082P06AtanP6 : Rat := ((35116821544085810077214197997616903173793516073879462508269369044495021842885181419898624706281172427089003869694225908969091416561 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G024082P06AtanH6_exact : hsum (-q11EdgeS005G024082P06AtanDown ^ 2) 6 0 = q11EdgeS005G024082P06AtanH6 := by
  have hBridge1 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge8 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (-5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082P06AtanH5_exact : hsum (-q11EdgeS005G024082P06AtanDown ^ 2) 5 1 = q11EdgeS005G024082P06AtanH5 := by
  have hBridge1 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge8 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (-5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P06AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P06AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-5722500862051660138761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH6)) = q11EdgeS005G024082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P06AtanDown ^ 2) 5 0 q11EdgeS005G024082P06AtanH6 q11EdgeS005G024082P06AtanH5 q11EdgeS005G024082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a286caf34298717 : q11EdgeS005G024082P06AtanH4 = N3.frac (3273043496181765289193135) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanH4_exact : hsum (-q11EdgeS005G024082P06AtanDown ^ 2) 4 2 = q11EdgeS005G024082P06AtanH4 := by
  have hBridge1 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge8 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (-5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P06AtanH4 = N3.frac (3273043496181765289193135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a286caf34298717
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P06AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P06AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5722500862051660138761 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-5722500862051660138761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH5) = N3.frac (-5722500862051660138761) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-5722500862051660138761 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3273043496181765289193135 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH5)) = N3.frac (3273043496181765289193135) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3273043496181765289193135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3273043496181765289193135 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH5)) = q11EdgeS005G024082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P06AtanDown ^ 2) 4 1 q11EdgeS005G024082P06AtanH5 q11EdgeS005G024082P06AtanH4 q11EdgeS005G024082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e6d8430b0db1d1d4 : q11EdgeS005G024082P06AtanH3 = N3.frac (990214602376214742909376596910944559954031374391) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanH3_exact : hsum (-q11EdgeS005G024082P06AtanDown ^ 2) 3 3 = q11EdgeS005G024082P06AtanH3 := by
  have hBridge1 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge8 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (-5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P06AtanH3 = N3.frac (990214602376214742909376596910944559954031374391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6d8430b0db1d1d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P06AtanH4 = N3.frac (3273043496181765289193135) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8a286caf34298717
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5722500862051660138761 : Int) * (3273043496181765289193135 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-2081110469825859050808103654500002294203178415 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH4) = N3.frac (-2081110469825859050808103654500002294203178415) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-2081110469825859050808103654500002294203178415 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (990214602376214742909376596910944559954031374391 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH4)) = N3.frac (990214602376214742909376596910944559954031374391) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (990214602376214742909376596910944559954031374391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (990214602376214742909376596910944559954031374391 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH4)) = q11EdgeS005G024082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P06AtanDown ^ 2) 3 2 q11EdgeS005G024082P06AtanH4 q11EdgeS005G024082P06AtanH3 q11EdgeS005G024082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_46429293a117cc18 : q11EdgeS005G024082P06AtanH2 = N3.frac (2097405355232923492838115107293073143767863660527207331141935527920835413) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanH2_exact : hsum (-q11EdgeS005G024082P06AtanDown ^ 2) 2 4 = q11EdgeS005G024082P06AtanH2 := by
  have hBridge1 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge8 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (-5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P06AtanH2 = N3.frac (2097405355232923492838115107293073143767863660527207331141935527920835413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_46429293a117cc18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P06AtanH3 = N3.frac (990214602376214742909376596910944559954031374391) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e6d8430b0db1d1d4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5722500862051660138761 : Int) * (990214602376214742909376596910944559954031374391 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-5666503915714030738357939657650139117415580580254345569624386601869551 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH3) = N3.frac (-5666503915714030738357939657650139117415580580254345569624386601869551) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-5666503915714030738357939657650139117415580580254345569624386601869551 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2097405355232923492838115107293073143767863660527207331141935527920835413 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH3)) = N3.frac (2097405355232923492838115107293073143767863660527207331141935527920835413) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2097405355232923492838115107293073143767863660527207331141935527920835413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2097405355232923492838115107293073143767863660527207331141935527920835413 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH3)) = q11EdgeS005G024082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P06AtanDown ^ 2) 2 3 q11EdgeS005G024082P06AtanH3 q11EdgeS005G024082P06AtanH2 q11EdgeS005G024082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0f410371cd284a92 : q11EdgeS005G024082P06AtanH1 = N3.frac (3176317041380254659151181427234886342747744297214535060805204611717831090720958055723194457827081) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanH1_exact : hsum (-q11EdgeS005G024082P06AtanDown ^ 2) 1 5 = q11EdgeS005G024082P06AtanH1 := by
  have hBridge1 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge8 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (-5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P06AtanH1 = N3.frac (3176317041380254659151181427234886342747744297214535060805204611717831090720958055723194457827081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0f410371cd284a92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P06AtanH2 = N3.frac (2097405355232923492838115107293073143767863660527207331141935527920835413) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_46429293a117cc18
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5722500862051660138761 : Int) * (2097405355232923492838115107293073143767863660527207331141935527920835413 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-12002403953392173150235561853055547367993100286966589665987810432018014584611132153258622743293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH2) = N3.frac (-12002403953392173150235561853055547367993100286966589665987810432018014584611132153258622743293) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-12002403953392173150235561853055547367993100286966589665987810432018014584611132153258622743293 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3176317041380254659151181427234886342747744297214535060805204611717831090720958055723194457827081 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH2)) = N3.frac (3176317041380254659151181427234886342747744297214535060805204611717831090720958055723194457827081) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3176317041380254659151181427234886342747744297214535060805204611717831090720958055723194457827081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3176317041380254659151181427234886342747744297214535060805204611717831090720958055723194457827081 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH2)) = q11EdgeS005G024082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P06AtanDown ^ 2) 1 4 q11EdgeS005G024082P06AtanH2 q11EdgeS005G024082P06AtanH1 q11EdgeS005G024082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_acad20b2efc38ed7 : q11EdgeS005G024082P06AtanH0 = N3.frac (964806607010010672478595953120762879435880097476811214777978997776724931063006795146558710856698116501028195292158750693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanH0_exact : hsum (-q11EdgeS005G024082P06AtanDown ^ 2) 0 6 = q11EdgeS005G024082P06AtanH0 := by
  have hBridge1 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge8 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (-5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P06AtanH0 = N3.frac (964806607010010672478595953120762879435880097476811214777978997776724931063006795146558710856698116501028195292158750693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_acad20b2efc38ed7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P06AtanH1 = N3.frac (3176317041380254659151181427234886342747744297214535060805204611717831090720958055723194457827081) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0f410371cd284a92
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5722500862051660138761 : Int) * (3176317041380254659151181427234886342747744297214535060805204611717831090720958055723194457827081 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-6058825669149295311959594946775764721284678147457391120266951703889653386684474318688809663666204888447118389001195547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH1) = N3.frac (-6058825669149295311959594946775764721284678147457391120266951703889653386684474318688809663666204888447118389001195547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-6058825669149295311959594946775764721284678147457391120266951703889653386684474318688809663666204888447118389001195547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (964806607010010672478595953120762879435880097476811214777978997776724931063006795146558710856698116501028195292158750693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH1)) = N3.frac (964806607010010672478595953120762879435880097476811214777978997776724931063006795146558710856698116501028195292158750693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (964806607010010672478595953120762879435880097476811214777978997776724931063006795146558710856698116501028195292158750693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (964806607010010672478595953120762879435880097476811214777978997776724931063006795146558710856698116501028195292158750693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P06AtanDown ^ 2)) * q11EdgeS005G024082P06AtanH1)) = q11EdgeS005G024082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P06AtanDown ^ 2) 0 5 q11EdgeS005G024082P06AtanH1 q11EdgeS005G024082P06AtanH0 q11EdgeS005G024082P06AtanH1_exact hBridge33
theorem q11EdgeS005G024082P06AtanP0_exact : (q11EdgeS005G024082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P06AtanP0 := by
  have hBridge1 : q11EdgeS005G024082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7e024cba1b766217 : q11EdgeS005G024082P06AtanP1 = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanP1_exact : (q11EdgeS005G024082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P06AtanP1 := by
  have hBridge1 : q11EdgeS005G024082P06AtanP1 = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e024cba1b766217
  have hBridge2 : q11EdgeS005G024082P06AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P06AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge10 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5722500862051660138761 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P06AtanP0 * (q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5722500862051660138761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (5722500862051660138761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P06AtanP0 * (q11EdgeS005G024082P06AtanDown ^ 2)) = q11EdgeS005G024082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06AtanDown ^ 2) 0 q11EdgeS005G024082P06AtanP0 q11EdgeS005G024082P06AtanP1 q11EdgeS005G024082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d2edbdcc298478db : q11EdgeS005G024082P06AtanP2 = N3.frac (32747016116181993421184392993900805774615121) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanP2_exact : (q11EdgeS005G024082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P06AtanP2 := by
  have hBridge1 : q11EdgeS005G024082P06AtanP2 = N3.frac (32747016116181993421184392993900805774615121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d2edbdcc298478db
  have hBridge2 : q11EdgeS005G024082P06AtanP1 = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7e024cba1b766217
  have hBridge3 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge10 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5722500862051660138761 : Int) * (5722500862051660138761 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (32747016116181993421184392993900805774615121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P06AtanP1 * (q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (32747016116181993421184392993900805774615121) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32747016116181993421184392993900805774615121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (32747016116181993421184392993900805774615121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P06AtanP1 * (q11EdgeS005G024082P06AtanDown ^ 2)) = q11EdgeS005G024082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06AtanDown ^ 2) 1 q11EdgeS005G024082P06AtanP1 q11EdgeS005G024082P06AtanP2 q11EdgeS005G024082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8d875ed47465671 : q11EdgeS005G024082P06AtanP3 = N3.frac (187394827954471064898176683046212096646762079493720629242228805081) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanP3_exact : (q11EdgeS005G024082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P06AtanP3 := by
  have hBridge1 : q11EdgeS005G024082P06AtanP3 = N3.frac (187394827954471064898176683046212096646762079493720629242228805081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f8d875ed47465671
  have hBridge2 : q11EdgeS005G024082P06AtanP2 = N3.frac (32747016116181993421184392993900805774615121) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d2edbdcc298478db
  have hBridge3 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge10 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32747016116181993421184392993900805774615121 : Int) * (5722500862051660138761 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (187394827954471064898176683046212096646762079493720629242228805081 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P06AtanP2 * (q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (187394827954471064898176683046212096646762079493720629242228805081) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (187394827954471064898176683046212096646762079493720629242228805081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (187394827954471064898176683046212096646762079493720629242228805081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P06AtanP2 * (q11EdgeS005G024082P06AtanDown ^ 2)) = q11EdgeS005G024082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06AtanDown ^ 2) 2 q11EdgeS005G024082P06AtanP2 q11EdgeS005G024082P06AtanP3 q11EdgeS005G024082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6f1fbc89408abb1d : q11EdgeS005G024082P06AtanP4 = N3.frac (1072367064513483208449095707963248752677985342499937296253835264212074254173395681844641) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanP4_exact : (q11EdgeS005G024082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P06AtanP4 := by
  have hBridge1 : q11EdgeS005G024082P06AtanP4 = N3.frac (1072367064513483208449095707963248752677985342499937296253835264212074254173395681844641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6f1fbc89408abb1d
  have hBridge2 : q11EdgeS005G024082P06AtanP3 = N3.frac (187394827954471064898176683046212096646762079493720629242228805081) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f8d875ed47465671
  have hBridge3 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge10 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (187394827954471064898176683046212096646762079493720629242228805081 : Int) * (5722500862051660138761 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1072367064513483208449095707963248752677985342499937296253835264212074254173395681844641 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P06AtanP3 * (q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (1072367064513483208449095707963248752677985342499937296253835264212074254173395681844641) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1072367064513483208449095707963248752677985342499937296253835264212074254173395681844641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1072367064513483208449095707963248752677985342499937296253835264212074254173395681844641 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P06AtanP3 * (q11EdgeS005G024082P06AtanDown ^ 2)) = q11EdgeS005G024082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06AtanDown ^ 2) 3 q11EdgeS005G024082P06AtanP3 q11EdgeS005G024082P06AtanP4 q11EdgeS005G024082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a75f463b036373e5 : q11EdgeS005G024082P06AtanP5 = N3.frac (6136621451114215902327968653444115023398546894130961305901992541617864965542894740125269076859194362504229801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanP5_exact : (q11EdgeS005G024082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P06AtanP5 := by
  have hBridge1 : q11EdgeS005G024082P06AtanP5 = N3.frac (6136621451114215902327968653444115023398546894130961305901992541617864965542894740125269076859194362504229801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a75f463b036373e5
  have hBridge2 : q11EdgeS005G024082P06AtanP4 = N3.frac (1072367064513483208449095707963248752677985342499937296253835264212074254173395681844641) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6f1fbc89408abb1d
  have hBridge3 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge10 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1072367064513483208449095707963248752677985342499937296253835264212074254173395681844641 : Int) * (5722500862051660138761 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (6136621451114215902327968653444115023398546894130961305901992541617864965542894740125269076859194362504229801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P06AtanP4 * (q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (6136621451114215902327968653444115023398546894130961305901992541617864965542894740125269076859194362504229801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6136621451114215902327968653444115023398546894130961305901992541617864965542894740125269076859194362504229801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (6136621451114215902327968653444115023398546894130961305901992541617864965542894740125269076859194362504229801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P06AtanP4 * (q11EdgeS005G024082P06AtanDown ^ 2)) = q11EdgeS005G024082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06AtanDown ^ 2) 4 q11EdgeS005G024082P06AtanP4 q11EdgeS005G024082P06AtanP5 q11EdgeS005G024082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ef8b15b6f1b4e217 : q11EdgeS005G024082P06AtanP6 = N3.frac (35116821544085810077214197997616903173793516073879462508269369044495021842885181419898624706281172427089003869694225908969091416561) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanP6_exact : (q11EdgeS005G024082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P06AtanP6 := by
  have hBridge1 : q11EdgeS005G024082P06AtanP6 = N3.frac (35116821544085810077214197997616903173793516073879462508269369044495021842885181419898624706281172427089003869694225908969091416561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ef8b15b6f1b4e217
  have hBridge2 : q11EdgeS005G024082P06AtanP5 = N3.frac (6136621451114215902327968653444115023398546894130961305901992541617864965542894740125269076859194362504229801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a75f463b036373e5
  have hBridge3 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (75647213181 : Int) * (75647213181 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (5722500862051660138761 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P06AtanDown ^ 2) = (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanDown) := pow_two q11EdgeS005G024082P06AtanDown
  have hBridge10 : (q11EdgeS005G024082P06AtanDown ^ 2) = N3.frac (5722500862051660138761) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6136621451114215902327968653444115023398546894130961305901992541617864965542894740125269076859194362504229801 : Int) * (5722500862051660138761 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (35116821544085810077214197997616903173793516073879462508269369044495021842885181419898624706281172427089003869694225908969091416561 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P06AtanP5 * (q11EdgeS005G024082P06AtanDown ^ 2)) = N3.frac (35116821544085810077214197997616903173793516073879462508269369044495021842885181419898624706281172427089003869694225908969091416561) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35116821544085810077214197997616903173793516073879462508269369044495021842885181419898624706281172427089003869694225908969091416561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (35116821544085810077214197997616903173793516073879462508269369044495021842885181419898624706281172427089003869694225908969091416561 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P06AtanP5 * (q11EdgeS005G024082P06AtanDown ^ 2)) = q11EdgeS005G024082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P06AtanDown ^ 2) 5 q11EdgeS005G024082P06AtanP5 q11EdgeS005G024082P06AtanP6 q11EdgeS005G024082P06AtanP5_exact hBridge19
def q11EdgeS005G024082P06AtanSeries : QI := ⟨((286758444777318157079983394871986212419955907476340661875309452946548454726371290511852084288011451348596525473241103510193719953054087635009692917321255891 : Rat) / (5005 * 2 ^ 507)), ((286758444781270923607406424580669430832333553300838092567723734747015486154099709100057831967360023111542466250351350632481493543463484601962021612235437101 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS005G024082P06AtanShifted : QI := ⟨((156042296517635791892571870003198921603831082297775852638889291573520302022541399804486400450045083842284685255480842564698848635601194326260638562302319906531346379957603 : Rat) / (477313995361328125 * 2 ^ 507)), ((156042296518012757084367228152510540670067854422244948232655537545280485400232954290786187478803825456606046695095893296503211660859151503503267960471621628886777401449117 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G024082P06AtanPositive : QI := ⟨((158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603 : Rat) / (477313995361328125 * 2 ^ 507)), ((158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS005G024082P06AtanValue : QI := ⟨((-108652702861 : Rat) / 137438953472), ((-217305405721 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_f0b94524f4e056c6 : q11EdgeS005G024082P06AtanSeries.lo = N3.frac (286758444777318157079983394871986212419955907476340661875309452946548454726371290511852084288011451348596525473241103510193719953054087635009692917321255891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c0a03c5b25f7365 : q11EdgeS005G024082P06AtanSeries.hi = N3.frac (286758444781270923607406424580669430832333553300838092567723734747015486154099709100057831967360023111542466250351350632481493543463484601962021612235437101) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanSeries_exact : atser q11EdgeS005G024082P06AtanRatio = q11EdgeS005G024082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082P06AtanRatio q11EdgeS005G024082P06AtanDown q11EdgeS005G024082P06AtanUp q11EdgeS005G024082P06AtanH0 q11EdgeS005G024082P06AtanP6 q11EdgeS005G024082P06AtanSeries
    q11EdgeS005G024082P06AtanDown_exact q11EdgeS005G024082P06AtanUp_exact q11EdgeS005G024082P06AtanH0_exact q11EdgeS005G024082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P06AtanDown = N3.frac (75647213181) (549755813888) := by simp only [q11EdgeS005G024082P06AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P06AtanUp = N3.frac (151294426363) (1099511627776) := by simp only [q11EdgeS005G024082P06AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P06AtanH0 = N3.frac (964806607010010672478595953120762879435880097476811214777978997776724931063006795146558710856698116501028195292158750693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_acad20b2efc38ed7
  have hBridge7 : q11EdgeS005G024082P06AtanP6 = N3.frac (35116821544085810077214197997616903173793516073879462508269369044495021842885181419898624706281172427089003869694225908969091416561) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ef8b15b6f1b4e217
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (75647213181 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G024082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (75647213181 : Int) * (964806607010010672478595953120762879435880097476811214777978997776724931063006795146558710856698116501028195292158750693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (72984931078923566342073517725290231778037422754183398168401354829156635900120803975303322938709181560714453694957633591368002484433 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanH0) = N3.frac (72984931078923566342073517725290231778037422754183398168401354829156635900120803975303322938709181560714453694957633591368002484433) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (75647213181 : Int) * (35116821544085810077214197997616903173793516073879462508269369044495021842885181419898624706281172427089003869694225908969091416561 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2656489685584592864668100506525669204356993602916309846060749935481277191841986806976931538564765360318621054991693052620558358328467240890541 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanP6) = N3.frac (2656489685584592864668100506525669204356993602916309846060749935481277191841986806976931538564765360318621054991693052620558358328467240890541) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2656489685584592864668100506525669204356993602916309846060749935481277191841986806976931538564765360318621054991693052620558358328467240890541 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2656489685584592864668100506525669204356993602916309846060749935481277191841986806976931538564765360318621054991693052620558358328467240890541 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanP6) / (13 : Rat)) = N3.frac (2656489685584592864668100506525669204356993602916309846060749935481277191841986806976931538564765360318621054991693052620558358328467240890541) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((72984931078923566342073517725290231778037422754183398168401354829156635900120803975303322938709181560714453694957633591368002484433 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2656489685584592864668100506525669204356993602916309846060749935481277191841986806976931538564765360318621054991693052620558358328467240890541 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (286758444777318157079983394871986212419955907476340661875309452946548454726371290511852084288011451348596525473241103510193719953054087635009692917321255891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanH0) - ((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanP6) / (13 : Rat))) = N3.frac (286758444777318157079983394871986212419955907476340661875309452946548454726371290511852084288011451348596525473241103510193719953054087635009692917321255891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((72984931078923566342073517725290231778037422754183398168401354829156635900120803975303322938709181560714453694957633591368002484433 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2656489685584592864668100506525669204356993602916309846060749935481277191841986806976931538564765360318621054991693052620558358328467240890541 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (286758444779363654137883531377780649809980672763695546949555011528015232176691873949570414129383688633291394800686441722537323603571917570922612692806972461 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanH0) + ((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanP6) / (13 : Rat))) = N3.frac (286758444779363654137883531377780649809980672763695546949555011528015232176691873949570414129383688633291394800686441722537323603571917570922612692806972461) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((151294426363 : Int) * 549755813888 - (75647213181 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G024082P06AtanUp - q11EdgeS005G024082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((286758444779363654137883531377780649809980672763695546949555011528015232176691873949570414129383688633291394800686441722537323603571917570922612692806972461 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (286758444781270923607406424580669430832333553300838092567723734747015486154099709100057831967360023111542466250351350632481493543463484601962021612235437101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanH0) + ((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P06AtanUp - q11EdgeS005G024082P06AtanDown)) = N3.frac (286758444781270923607406424580669430832333553300838092567723734747015486154099709100057831967360023111542466250351350632481493543463484601962021612235437101) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G024082P06AtanSeries.lo = N3.frac (286758444777318157079983394871986212419955907476340661875309452946548454726371290511852084288011451348596525473241103510193719953054087635009692917321255891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0b94524f4e056c6
  have hBridge52 : q11EdgeS005G024082P06AtanSeries.hi = N3.frac (286758444781270923607406424580669430832333553300838092567723734747015486154099709100057831967360023111542466250351350632481493543463484601962021612235437101) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c0a03c5b25f7365
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (286758444777318157079983394871986212419955907476340661875309452946548454726371290511852084288011451348596525473241103510193719953054087635009692917321255891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (286758444777318157079983394871986212419955907476340661875309452946548454726371290511852084288011451348596525473241103510193719953054087635009692917321255891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanH0) - ((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanP6) / (13 : Rat))) = q11EdgeS005G024082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (286758444781270923607406424580669430832333553300838092567723734747015486154099709100057831967360023111542466250351350632481493543463484601962021612235437101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (286758444781270923607406424580669430832333553300838092567723734747015486154099709100057831967360023111542466250351350632481493543463484601962021612235437101 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanH0) + ((q11EdgeS005G024082P06AtanDown * q11EdgeS005G024082P06AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P06AtanUp - q11EdgeS005G024082P06AtanDown)) = q11EdgeS005G024082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a43df8865890d4e5 : q11EdgeS005G024082P06AtanShifted.lo = N3.frac (156042296517635791892571870003198921603831082297775852638889291573520302022541399804486400450045083842284685255480842564698848635601194326260638562302319906531346379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fe6c27825aea51b : q11EdgeS005G024082P06AtanShifted.hi = N3.frac (156042296518012757084367228152510540670067854422244948232655537545280485400232954290786187478803825456606046695095893296503211660859151503503267960471621628886777401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanShifted_exact : atanS q11EdgeS005G024082P06AtanReduced = q11EdgeS005G024082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082P06AtanReduced q11EdgeS005G024082P06AtanRatio q11EdgeS005G024082P06AtanIndex q11EdgeS005G024082P06AtanSeries q11EdgeS005G024082P06AtanShifted
    q11EdgeS005G024082P06AtanIndex_exact q11EdgeS005G024082P06AtanRatio_exact q11EdgeS005G024082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P06AtanSeries.lo = N3.frac (286758444777318157079983394871986212419955907476340661875309452946548454726371290511852084288011451348596525473241103510193719953054087635009692917321255891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0b94524f4e056c6
  have hBridge9 : q11EdgeS005G024082P06AtanSeries.hi = N3.frac (286758444781270923607406424580669430832333553300838092567723734747015486154099709100057831967360023111542466250351350632481493543463484601962021612235437101) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c0a03c5b25f7365
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (286758444777318157079983394871986212419955907476340661875309452946548454726371290511852084288011451348596525473241103510193719953054087635009692917321255891 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (156042296517635791892571870003198921603831082297775852638889291573520302022541399804486400450045083842284685255480842564698848635601194326260638562302319906531346379957603 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G024082P06AtanSeries.lo) = N3.frac (156042296517635791892571870003198921603831082297775852638889291573520302022541399804486400450045083842284685255480842564698848635601194326260638562302319906531346379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (286758444781270923607406424580669430832333553300838092567723734747015486154099709100057831967360023111542466250351350632481493543463484601962021612235437101 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (156042296518012757084367228152510540670067854422244948232655537545280485400232954290786187478803825456606046695095893296503211660859151503503267960471621628886777401449117 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G024082P06AtanSeries.hi) = N3.frac (156042296518012757084367228152510540670067854422244948232655537545280485400232954290786187478803825456606046695095893296503211660859151503503267960471621628886777401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082P06AtanShifted.lo = N3.frac (156042296517635791892571870003198921603831082297775852638889291573520302022541399804486400450045083842284685255480842564698848635601194326260638562302319906531346379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a43df8865890d4e5
  have hBridge21 : q11EdgeS005G024082P06AtanShifted.hi = N3.frac (156042296518012757084367228152510540670067854422244948232655537545280485400232954290786187478803825456606046695095893296503211660859151503503267960471621628886777401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fe6c27825aea51b
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (156042296517635791892571870003198921603831082297775852638889291573520302022541399804486400450045083842284685255480842564698848635601194326260638562302319906531346379957603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (156042296517635791892571870003198921603831082297775852638889291573520302022541399804486400450045083842284685255480842564698848635601194326260638562302319906531346379957603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G024082P06AtanSeries.lo) = q11EdgeS005G024082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (156042296518012757084367228152510540670067854422244948232655537545280485400232954290786187478803825456606046695095893296503211660859151503503267960471621628886777401449117 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (156042296518012757084367228152510540670067854422244948232655537545280485400232954290786187478803825456606046695095893296503211660859151503503267960471621628886777401449117 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G024082P06AtanSeries.hi) = q11EdgeS005G024082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bd69c6fd38f83f94 : q11EdgeS005G024082P06AtanPositive.lo = N3.frac (158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2956f2ae05b91479 : q11EdgeS005G024082P06AtanPositive.hi = N3.frac (158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G024082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P06AtanPositive_exact : atanP q11EdgeS005G024082P06AtanMagnitude = q11EdgeS005G024082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082P06AtanMagnitude q11EdgeS005G024082P06AtanReduced q11EdgeS005G024082P06AtanShifted q11EdgeS005G024082P06AtanPositive
    q11EdgeS005G024082P06AtanReduced_exact q11EdgeS005G024082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P06AtanMagnitude = N3.frac (28928254129801910195631) (28631571051950000000000) := by simp only [q11EdgeS005G024082P06AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 28631571051950000000000 < (28928254129801910195631 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G024082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G024082P06AtanShifted.lo = N3.frac (156042296517635791892571870003198921603831082297775852638889291573520302022541399804486400450045083842284685255480842564698848635601194326260638562302319906531346379957603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a43df8865890d4e5
  have hBridge24 : q11EdgeS005G024082P06AtanShifted.hi = N3.frac (156042296518012757084367228152510540670067854422244948232655537545280485400232954290786187478803825456606046695095893296503211660859151503503267960471621628886777401449117) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fe6c27825aea51b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (156042296518012757084367228152510540670067854422244948232655537545280485400232954290786187478803825456606046695095893296503211660859151503503267960471621628886777401449117 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082P06AtanShifted.hi) = N3.frac (158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (156042296517635791892571870003198921603831082297775852638889291573520302022541399804486400450045083842284685255480842564698848635601194326260638562302319906531346379957603 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082P06AtanShifted.lo) = N3.frac (158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G024082P06AtanPositive.lo = N3.frac (158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd69c6fd38f83f94
  have hBridge46 : q11EdgeS005G024082P06AtanPositive.hi = N3.frac (158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2956f2ae05b91479
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G024082P06AtanShifted.hi) = q11EdgeS005G024082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G024082P06AtanShifted.lo) = q11EdgeS005G024082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G024082P06AtanValue_exact : atanI q11EdgeS005G024082P06AtanArgument = q11EdgeS005G024082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082P06AtanArgument q11EdgeS005G024082P06AtanMagnitude q11EdgeS005G024082P06AtanPositive q11EdgeS005G024082P06AtanValue
    q11EdgeS005G024082P06AtanMagnitude_exact q11EdgeS005G024082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P06AtanArgument = N3.frac (-28928254129801910195631) (28631571051950000000000) := by simp only [q11EdgeS005G024082P06AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (28631571051950000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-28928254129801910195631 : Int) * 1 < (0 : Int) * 28631571051950000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P06AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P06AtanPositive.lo = N3.frac (158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bd69c6fd38f83f94
  have hBridge10 : q11EdgeS005G024082P06AtanPositive.hi = N3.frac (158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2956f2ae05b91479
  have hBridge11 : (-q11EdgeS005G024082P06AtanPositive.hi) = N3.frac (-158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-869221622888 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (-158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 189475635635582522292249653494258311434310479053059649218987842245430827450614610023256681501568219572829661688458414041054637683733113923512733591284317079296700357541888 rfl
  have hInt14 : (-158103929861222944680327077043130007869324365820696453130880424777860748336967051292065128428120764060127360055015349801697365296731095537921339351640410777991881043745437 : Int) * 1099511627776 < ((-869221622888 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10516063491861204018980991435211094777167712358629062589653189216008987625134854664130608685091330067553490826903379848119341430184810786349440243979682920703299642458111 rfl
  have hBridge15 : (rdn (-q11EdgeS005G024082P06AtanPositive.hi)) = N3.frac (-869221622888) 1099511627776 := root129_rdn_cert (-869221622888 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G024082P06AtanPositive.lo) = N3.frac (-158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603) (((477313995361328125 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-869221622884 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (-158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3978150998523615235601304045381805983748818604340618318858695739627528325797139326717921401408832739601926622572013086196572811750390271401000938814544724622685421699071 rfl
  have hInt19 : (-158103929860845979487531760398181170171531440471580010506056787849042121400232291648458142323983275122369062164467001321691086508896329391232840057901519432087139153077603 : Int) * 1099511627776 ≤ (-869221622884 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 196013548128920111075629340884087600227729372807348093489782335721812286749952325360669368785250716900781225892789780802977406302167534438461172896449455275377314578300928 rfl
  have hBridge20 : (rup (-q11EdgeS005G024082P06AtanPositive.lo)) = N3.frac (-869221622884) 1099511627776 := root129_rup_cert (-869221622884 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P06AtanValue.lo = N3.frac (-108652702861) (137438953472) := by simp only [q11EdgeS005G024082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G024082P06AtanValue.hi = N3.frac (-217305405721) (274877906944) := by simp only [q11EdgeS005G024082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-869221622888 : Int) * 137438953472 = (-108652702861 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G024082P06AtanPositive.hi)) = q11EdgeS005G024082P06AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-869221622884 : Int) * 274877906944 = (-217305405721 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G024082P06AtanPositive.lo)) = q11EdgeS005G024082P06AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G024082P06 : EV := ⟨⟨((22393299345 : Rat) / 274877906944), ((44786598693 : Rat) / 549755813888)⟩, ⟨((253831940979 : Rat) / 2199023255552), ((253831940983 : Rat) / 2199023255552)⟩, ⟨((-108652702861 : Rat) / 137438953472), ((-217305405721 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G024082P06AtU_exact : edge q11EdgeS005G024082P06U q11EdgeS005G024082Y = q11EdgeS005G024082P06 := by
  refine q11Edge082_exact q11EdgeS005G024082P06U q11EdgeS005G024082Y q11EdgeS005G024082P06LogArgument q11EdgeS005G024082P06AtanArgument q11EdgeS005G024082P06LogValue q11EdgeS005G024082P06AtanValue q11EdgeS005G024082P06
    q11EdgeS005G024082P06LogArgument_exact q11EdgeS005G024082P06AtanArgument_exact q11EdgeS005G024082P06LogValue_exact q11EdgeS005G024082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P06U = N3.frac (-28928254129801910195631) (36264348921754399405000) := by simp only [q11EdgeS005G024082P06U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (-28928254129801910195631 : Int) * 1 < (0 : Int) * 36264348921754399405000 := by decide +kernel
  have hBridge19 : q11EdgeS005G024082P06U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082P06LogValue.lo = N3.frac (253831940979) (1099511627776) := by simp only [q11EdgeS005G024082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082P06LogValue.hi = N3.frac (253831940983) (1099511627776) := by simp only [q11EdgeS005G024082P06LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (253831940979 : Int) * (2199023255552 : Int) = (253831940979 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.lo) = N3.frac (253831940979) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (253831940983 : Int) * (2199023255552 : Int) = (253831940983 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.hi) = N3.frac (253831940983) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082P06AtanValue.lo = N3.frac (-108652702861) (137438953472) := by simp only [q11EdgeS005G024082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082P06AtanValue.hi = N3.frac (-217305405721) (274877906944) := by simp only [q11EdgeS005G024082P06AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((253831940983 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1945191314569 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1945191314569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-28928254129801910195631 : Int) * (-1945191314569 : Int) * (79746146626390020294961591746560000 : Int) = (56270988678935480853006748850448039 : Int) * 36264348921754399405000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.hi) - (1 : Rat))) = N3.frac (56270988678935480853006748850448039) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (7787709631483400419429842944 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (-108652702861 : Int) * (7787709631483400419429842944 : Int) = (-4860777471798644600982734375 : Int) * 7252869784350879881 * 137438953472 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082P06AtanValue.lo) = N3.frac (-4860777471798644600982734375) (7787709631483400419429842944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (7787709631483400419429842944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((56270988678935480853006748850448039 : Int) * 7787709631483400419429842944 + (-4860777471798644600982734375 : Int) * 79746146626390020294961591746560000) * (79746146626390020294961591746560000 : Int) = (6496627367717360138943548850448039 : Int) * 79746146626390020294961591746560000 * 7787709631483400419429842944 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P06AtanValue.lo)) = N3.frac (6496627367717360138943548850448039) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((253831940979 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1945191314573 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1945191314573) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-28928254129801910195631 : Int) * (-1945191314573 : Int) * (79746146626390020294961591746560000 : Int) = (56270988679051193869525956491230563 : Int) * 36264348921754399405000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.lo) - (1 : Rat))) = N3.frac (56270988679051193869525956491230563) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (15575419262966800838859685888 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (-217305405721 : Int) * (15575419262966800838859685888 : Int) = (-9721554943552552372196796875 : Int) * 7252869784350879881 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082P06AtanValue.hi) = N3.frac (-9721554943552552372196796875) (15575419262966800838859685888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (15575419262966800838859685888 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (79746146626390020294961591746560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((56270988679051193869525956491230563 : Int) * 15575419262966800838859685888 + (-9721554943552552372196796875 : Int) * 79746146626390020294961591746560000) * (79746146626390020294961591746560000 : Int) = (6496627368062125723878356491230563 : Int) * 79746146626390020294961591746560000 * 15575419262966800838859685888 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P06AtanValue.hi)) = N3.frac (6496627368062125723878356491230563) (79746146626390020294961591746560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (79746146626390020294961591746560000 : Nat) := by decide +kernel
  have hInt79 : (89573197380 : Int) * 79746146626390020294961591746560000 ≤ (6496627367717360138943548850448039 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (6496627367717360138943548850448039 : Int) * 1099511627776 < ((89573197380 : Int)+1) * 79746146626390020294961591746560000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P06AtanValue.lo))) = N3.frac (89573197380) 1099511627776 := root129_rdn_cert (89573197380 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (79746146626390020294961591746560000 : Nat) := by decide +kernel
  have hInt83 : ((89573197386 : Int)-1) * 79746146626390020294961591746560000 < (6496627368062125723878356491230563 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (6496627368062125723878356491230563 : Int) * 1099511627776 ≤ (89573197386 : Int) * 79746146626390020294961591746560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P06AtanValue.hi))) = N3.frac (89573197386) 1099511627776 := root129_rup_cert (89573197386 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082P06.g.lo = N3.frac (22393299345) (274877906944) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (89573197380 : Int) * 274877906944 = (22393299345 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P06AtanValue.lo))) = q11EdgeS005G024082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082P06.g.hi = N3.frac (44786598693) (549755813888) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (89573197386 : Int) * 549755813888 = (44786598693 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P06AtanValue.hi))) = q11EdgeS005G024082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082P06.l.lo = N3.frac (253831940979) (2199023255552) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (253831940979 : Int) * 2199023255552 = (253831940979 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.lo) = q11EdgeS005G024082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082P06.l.hi = N3.frac (253831940983) (2199023255552) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (253831940983 : Int) * 2199023255552 = (253831940983 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P06LogValue.hi) = q11EdgeS005G024082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082P06.a.lo = N3.frac (-108652702861) (137438953472) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-108652702861 : Int) * 137438953472 = (-108652702861 : Int) * 137438953472 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082P06AtanValue.lo = q11EdgeS005G024082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082P06.a.hi = N3.frac (-217305405721) (274877906944) := by simp only [q11EdgeS005G024082P06, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-217305405721 : Int) * 274877906944 = (-217305405721 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082P06AtanValue.hi = q11EdgeS005G024082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082P06_exact : edge (q11EdgeS005G024082X - pinnedEdge 6) q11EdgeS005G024082Y = q11EdgeS005G024082P06 := by
  rw [q11EdgeS005G024082P06U_exact]
  exact q11EdgeS005G024082P06AtU_exact

end Li2Lean.P0.Q11Data
end
