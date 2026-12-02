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

def q11EdgeS005G024082P03U : Rat := ((-3832280821036002604689 : Rat) / 9066087230438599851250)
def q11EdgeS005G024082P03LogArgument : Rat := ((65921805097709205073837851176882392404786721 : Rat) / 82193937669921841921187418904516522126562500)
def q11EdgeS005G024082P03AtanArgument : Rat := ((-3832280821036002604689 : Rat) / 7157892762987500000000)
theorem q11EdgeS005G024082P03U_exact : q11EdgeS005G024082X - pinnedEdge 3 = q11EdgeS005G024082P03U := by
  have hBridge1 : q11EdgeS005G024082X = N3.frac (7336094791952489209369) (36264348921754399405000) := by simp only [q11EdgeS005G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (36264348921754399405000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9066087230438599851250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((7336094791952489209369 : Int) * 32 - (20 : Int) * 36264348921754399405000) * (9066087230438599851250 : Int) = (-3832280821036002604689 : Int) * 36264348921754399405000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082X - pinnedEdge 3) = N3.frac (-3832280821036002604689) (9066087230438599851250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G024082P03U = N3.frac (-3832280821036002604689) (9066087230438599851250) := by simp only [q11EdgeS005G024082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9066087230438599851250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9066087230438599851250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3832280821036002604689 : Int) * 9066087230438599851250 = (-3832280821036002604689 : Int) * 9066087230438599851250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G024082X - pinnedEdge 3) = q11EdgeS005G024082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G024082P03LogArgument_exact : q11EdgeS005G024082P03U ^ 2 + q11EdgeS005G024082Y ^ 2 = q11EdgeS005G024082P03LogArgument := by
  have hBridge1 : q11EdgeS005G024082P03U = N3.frac (-3832280821036002604689) (9066087230438599851250) := by simp only [q11EdgeS005G024082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (9066087230438599851250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (9066087230438599851250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-3832280821036002604689 : Int) * (-3832280821036002604689 : Int) * (82193937669921841921187418904516522126562500 : Int) = (14686376291280378223912694926882392404786721 : Int) * 9066087230438599851250 * 9066087230438599851250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P03U * q11EdgeS005G024082P03U) = N3.frac (14686376291280378223912694926882392404786721) (82193937669921841921187418904516522126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03U ^ 2) = (q11EdgeS005G024082P03U * q11EdgeS005G024082P03U) := pow_two q11EdgeS005G024082P03U
  have hBridge8 : (q11EdgeS005G024082P03U ^ 2) = N3.frac (14686376291280378223912694926882392404786721) (82193937669921841921187418904516522126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5726314210390000000 : Int) * (5726314210390000000 : Int) * (52604120108749978829559948098890574161 : Int) = (32790674436114449183952100000000000000 : Int) * 7252869784350879881 * 7252869784350879881 := by decide +kernel
  have hBridge14 : (q11EdgeS005G024082Y * q11EdgeS005G024082Y) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G024082Y ^ 2) = (q11EdgeS005G024082Y * q11EdgeS005G024082Y) := pow_two q11EdgeS005G024082Y
  have hBridge16 : (q11EdgeS005G024082Y ^ 2) = N3.frac (32790674436114449183952100000000000000) (52604120108749978829559948098890574161) := hBridge15.trans hBridge14
  have hInt17 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (52604120108749978829559948098890574161 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((14686376291280378223912694926882392404786721 : Int) * 52604120108749978829559948098890574161 + (32790674436114449183952100000000000000 : Int) * 82193937669921841921187418904516522126562500) * (82193937669921841921187418904516522126562500 : Int) = (65921805097709205073837851176882392404786721 : Int) * 82193937669921841921187418904516522126562500 * 52604120108749978829559948098890574161 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G024082P03U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = N3.frac (65921805097709205073837851176882392404786721) (82193937669921841921187418904516522126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G024082P03LogArgument = N3.frac (65921805097709205073837851176882392404786721) (82193937669921841921187418904516522126562500) := by simp only [q11EdgeS005G024082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (65921805097709205073837851176882392404786721 : Int) * 82193937669921841921187418904516522126562500 = (65921805097709205073837851176882392404786721 : Int) * 82193937669921841921187418904516522126562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G024082P03U ^ 2) + (q11EdgeS005G024082Y ^ 2)) = q11EdgeS005G024082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G024082P03AtanArgument_exact : q11EdgeS005G024082P03U / q11EdgeS005G024082Y = q11EdgeS005G024082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G024082P03U = N3.frac (-3832280821036002604689) (9066087230438599851250) := by simp only [q11EdgeS005G024082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082Y = N3.frac (5726314210390000000) (7252869784350879881) := by simp only [q11EdgeS005G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (9066087230438599851250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5726314210390000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-3832280821036002604689 : Int) * 7252869784350879881 * (7157892762987500000000 : Int) = (-3832280821036002604689 : Int) * 9066087230438599851250 * (5726314210390000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P03U / q11EdgeS005G024082Y) = N3.frac (-3832280821036002604689) (7157892762987500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G024082P03AtanArgument = N3.frac (-3832280821036002604689) (7157892762987500000000) := by simp only [q11EdgeS005G024082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3832280821036002604689 : Int) * 7157892762987500000000 = (-3832280821036002604689 : Int) * 7157892762987500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P03U / q11EdgeS005G024082Y) = q11EdgeS005G024082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G024082P03LogK : Int := 0
def q11EdgeS005G024082P03LogDown : Rat := ((881838652383 : Rat) / 1099511627776)
def q11EdgeS005G024082P03LogUp : Rat := ((27557457887 : Rat) / 34359738368)
def q11EdgeS005G024082P03LogY : Rat := ((-217672975393 : Rat) / 1981350280159)
theorem q11EdgeS005G024082P03LogK_exact : logRed q11EdgeS005G024082P03LogArgument = q11EdgeS005G024082P03LogK := by
  have hBridge1 : q11EdgeS005G024082P03LogArgument = N3.frac (65921805097709205073837851176882392404786721) (82193937669921841921187418904516522126562500) := by simp only [q11EdgeS005G024082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (82193937669921841921187418904516522126562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (38628716823782374629167420644205827819796181 : Int) * 65921805097709205073837851176882392404786721 + (-30981296356164751623797042916968933642626157 : Int) * 82193937669921841921187418904516522126562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G024082P03LogArgument.num = (65921805097709205073837851176882392404786721 : Int) ∧ q11EdgeS005G024082P03LogArgument.den = (82193937669921841921187418904516522126562500 : Nat) := N3.canonical hInt2 (38628716823782374629167420644205827819796181) (-30981296356164751623797042916968933642626157) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 65921805097709205073837851176882392404786721 := by decide +kernel
  have hInt6 : (65921805097709205073837851176882392404786721 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 65921805097709205073837851176882392404786721 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 82193937669921841921187418904516522126562500 := by decide +kernel
  have hInt9 : (82193937669921841921187418904516522126562500 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 82193937669921841921187418904516522126562500 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (65921805097709205073837851176882392404786721 : Int) * 1 * (82193937669921841921187418904516522126562500 : Int) = (65921805097709205073837851176882392404786721 : Int) * 82193937669921841921187418904516522126562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P03LogArgument / pow2z (0 : Int)) = N3.frac (65921805097709205073837851176882392404786721) (82193937669921841921187418904516522126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (82193937669921841921187418904516522126562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (65921805097709205073837851176882392404786721 : Int) * 3 ≤ (4 : Int) * 82193937669921841921187418904516522126562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G024082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (82193937669921841921187418904516522126562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 82193937669921841921187418904516522126562500 ≤ (65921805097709205073837851176882392404786721 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G024082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 145 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G024082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G024082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 65921805097709205073837851176882392404786721 : Int) - (Nat.log2 82193937669921841921187418904516522126562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G024082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G024082P03LogDown_exact : rdn (q11EdgeS005G024082P03LogArgument / pow2z q11EdgeS005G024082P03LogK) = q11EdgeS005G024082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P03LogArgument = N3.frac (65921805097709205073837851176882392404786721) (82193937669921841921187418904516522126562500) := by simp only [q11EdgeS005G024082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65921805097709205073837851176882392404786721 : Int) * 1 * (82193937669921841921187418904516522126562500 : Int) = (65921805097709205073837851176882392404786721 : Int) * 82193937669921841921187418904516522126562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P03LogArgument / pow2z q11EdgeS005G024082P03LogK) = N3.frac (65921805097709205073837851176882392404786721) (82193937669921841921187418904516522126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (82193937669921841921187418904516522126562500 : Nat) := by decide +kernel
  have hInt17 : (881838652383 : Int) * 82193937669921841921187418904516522126562500 ≤ (65921805097709205073837851176882392404786721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (65921805097709205073837851176882392404786721 : Int) * 1099511627776 < ((881838652383 : Int)+1) * 82193937669921841921187418904516522126562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G024082P03LogArgument / pow2z q11EdgeS005G024082P03LogK)) = N3.frac (881838652383) 1099511627776 := root129_rdn_cert (881838652383 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P03LogDown = N3.frac (881838652383) (1099511627776) := by simp only [q11EdgeS005G024082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (881838652383 : Int) * 1099511627776 = (881838652383 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G024082P03LogArgument / pow2z q11EdgeS005G024082P03LogK)) = q11EdgeS005G024082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P03LogUp_exact : rup (q11EdgeS005G024082P03LogArgument / pow2z q11EdgeS005G024082P03LogK) = q11EdgeS005G024082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G024082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G024082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G024082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P03LogArgument = N3.frac (65921805097709205073837851176882392404786721) (82193937669921841921187418904516522126562500) := by simp only [q11EdgeS005G024082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (82193937669921841921187418904516522126562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (65921805097709205073837851176882392404786721 : Int) * 1 * (82193937669921841921187418904516522126562500 : Int) = (65921805097709205073837851176882392404786721 : Int) * 82193937669921841921187418904516522126562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P03LogArgument / pow2z q11EdgeS005G024082P03LogK) = N3.frac (65921805097709205073837851176882392404786721) (82193937669921841921187418904516522126562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (82193937669921841921187418904516522126562500 : Nat) := by decide +kernel
  have hInt17 : ((881838652384 : Int)-1) * 82193937669921841921187418904516522126562500 < (65921805097709205073837851176882392404786721 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (65921805097709205073837851176882392404786721 : Int) * 1099511627776 ≤ (881838652384 : Int) * 82193937669921841921187418904516522126562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G024082P03LogArgument / pow2z q11EdgeS005G024082P03LogK)) = N3.frac (881838652384) 1099511627776 := root129_rup_cert (881838652384 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G024082P03LogUp = N3.frac (27557457887) (34359738368) := by simp only [q11EdgeS005G024082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (881838652384 : Int) * 34359738368 = (27557457887 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G024082P03LogArgument / pow2z q11EdgeS005G024082P03LogK)) = q11EdgeS005G024082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G024082P03LogY_exact : logCoordinate q11EdgeS005G024082P03LogDown = q11EdgeS005G024082P03LogY := by
  have hBridge1 : q11EdgeS005G024082P03LogDown = N3.frac (881838652383) (1099511627776) := by simp only [q11EdgeS005G024082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((881838652383 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-217672975393 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G024082P03LogDown - (1 : Rat)) = N3.frac (-217672975393) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((881838652383 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1981350280159 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G024082P03LogDown + (1 : Rat)) = N3.frac (1981350280159) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-217672975393 : Int) * 1099511627776 * (1981350280159 : Int) = (-217672975393 : Int) * 1099511627776 * (1981350280159 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G024082P03LogDown - (1 : Rat)) / (q11EdgeS005G024082P03LogDown + (1 : Rat))) = N3.frac (-217672975393) (1981350280159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G024082P03LogDown = ((q11EdgeS005G024082P03LogDown - (1 : Rat)) / (q11EdgeS005G024082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G024082P03LogDown = N3.frac (-217672975393) (1981350280159) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-217672975393 : Int) * 1981350280159 = (-217672975393 : Int) * 1981350280159 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G024082P03LogDown = q11EdgeS005G024082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G024082P03LogH0 : Rat := ((3243936016913024023540639000468772456125212750261016116196463049097192872237795599584513471773605483832482225828383077868810348 : Rat) / 3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465)
def q11EdgeS005G024082P03LogH1 : Rat := ((276333106526289174687469880808224731782244320297338508001006400783642756093889317834158093397193367267 : Rat) / 822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265)
def q11EdgeS005G024082P03LogH2 : Rat := ((42292562586157443982134764674986936505488765550239053170771750299943610421088 : Rat) / 209638383772212776821715924488613726039249859180077936103437442968753185237065)
def q11EdgeS005G024082P03LogH3 : Rat := ((1540203012668265895754504679362492107644519607292015 : Rat) / 10680172744963094967620686355733777442601753969009973)
def q11EdgeS005G024082P03LogH4 : Rat := ((43609671977495599931258132 : Rat) / 388649144335928631117462819)
def q11EdgeS005G024082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P03LogP1 : Rat := ((47381524216441583504449 : Rat) / 3925748932686147789065281)
def q11EdgeS005G024082P03LogP2 : Rat := ((2245008837073240213675067870465369460002793601 : Rat) / 15411504682486428524705175116498957348631679608961)
def q11EdgeS005G024082P03LogP3 : Rat := ((106371940579911088619624018145932684302127229864072914151659612230849 : Rat) / 60501698058358665749412965220379141714069223428593920953372999413781583041)
def q11EdgeS005G024082P03LogP4 : Rat := ((5040064678536942422853955360438221079052776124347352082335394900856691453177658724206547201 : Rat) / 237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521)
def q11EdgeS005G024082P03LogP5 : Rat := ((238805946618530002282450363411179766865284080874242237031064079254335566502890089715401878526356584915927711997249 : Rat) / 932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401)
def q11EdgeS005G024082P03LogP6 : Rat := ((11314989742736135384259528465553546889062694455060105960247754438122554464639376198070094556871654097015155550682110229983483594467260801 : Rat) / 3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681)
theorem q11EdgeS005G024082P03LogH6_exact : hsum (q11EdgeS005G024082P03LogY ^ 2) 6 0 = q11EdgeS005G024082P03LogH6 := by
  have hBridge1 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge8 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G024082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G024082P03LogH5_exact : hsum (q11EdgeS005G024082P03LogY ^ 2) 5 1 = q11EdgeS005G024082P03LogH5 := by
  have hBridge1 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge8 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47381524216441583504449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3925748932686147789065281 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH6)) = q11EdgeS005G024082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 5 0 q11EdgeS005G024082P03LogH6 q11EdgeS005G024082P03LogH5 q11EdgeS005G024082P03LogH6_exact hBridge32
theorem q11EdgeS005G024082P03LogH4_exact : hsum (q11EdgeS005G024082P03LogY ^ 2) 4 2 = q11EdgeS005G024082P03LogH4 := by
  have hBridge1 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge8 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P03LogH4 = N3.frac (43609671977495599931258132) (388649144335928631117462819) := by simp only [q11EdgeS005G024082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (43183238259547625679718091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47381524216441583504449 : Int) * (1 : Int) * (43183238259547625679718091 : Int) = (47381524216441583504449 : Int) * 3925748932686147789065281 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH5) = N3.frac (47381524216441583504449) (43183238259547625679718091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (43183238259547625679718091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (388649144335928631117462819 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 43183238259547625679718091 + (47381524216441583504449 : Int) * 9) * (388649144335928631117462819 : Int) = (43609671977495599931258132 : Int) * 9 * 43183238259547625679718091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH5)) = N3.frac (43609671977495599931258132) (388649144335928631117462819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (388649144335928631117462819 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (388649144335928631117462819 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (43609671977495599931258132 : Int) * 388649144335928631117462819 = (43609671977495599931258132 : Int) * 388649144335928631117462819 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH5)) = q11EdgeS005G024082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 4 1 q11EdgeS005G024082P03LogH5 q11EdgeS005G024082P03LogH4 q11EdgeS005G024082P03LogH5_exact hBridge32
theorem q11EdgeS005G024082P03LogH3_exact : hsum (q11EdgeS005G024082P03LogY ^ 2) 3 3 = q11EdgeS005G024082P03LogH3 := by
  have hBridge1 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge8 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P03LogH3 = N3.frac (1540203012668265895754504679362492107644519607292015) (10680172744963094967620686355733777442601753969009973) := by simp only [q11EdgeS005G024082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P03LogH4 = N3.frac (43609671977495599931258132) (388649144335928631117462819) := by simp only [q11EdgeS005G024082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (388649144335928631117462819 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1525738963566156423945812336533396777514536281287139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47381524216441583504449 : Int) * (43609671977495599931258132 : Int) * (1525738963566156423945812336533396777514536281287139 : Int) = (2066292728872781686956048975585047161426189429268 : Int) * 3925748932686147789065281 * 388649144335928631117462819 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH4) = N3.frac (2066292728872781686956048975585047161426189429268) (1525738963566156423945812336533396777514536281287139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1525738963566156423945812336533396777514536281287139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10680172744963094967620686355733777442601753969009973 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1525738963566156423945812336533396777514536281287139 + (2066292728872781686956048975585047161426189429268 : Int) * 7) * (10680172744963094967620686355733777442601753969009973 : Int) = (1540203012668265895754504679362492107644519607292015 : Int) * 7 * 1525738963566156423945812336533396777514536281287139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH4)) = N3.frac (1540203012668265895754504679362492107644519607292015) (10680172744963094967620686355733777442601753969009973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10680172744963094967620686355733777442601753969009973 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10680172744963094967620686355733777442601753969009973 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1540203012668265895754504679362492107644519607292015 : Int) * 10680172744963094967620686355733777442601753969009973 = (1540203012668265895754504679362492107644519607292015 : Int) * 10680172744963094967620686355733777442601753969009973 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH4)) = q11EdgeS005G024082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 3 2 q11EdgeS005G024082P03LogH4 q11EdgeS005G024082P03LogH3 q11EdgeS005G024082P03LogH4_exact hBridge32
theorem q11EdgeS005G024082P03LogH2_exact : hsum (q11EdgeS005G024082P03LogY ^ 2) 2 4 = q11EdgeS005G024082P03LogH2 := by
  have hBridge1 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge8 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P03LogH2 = N3.frac (42292562586157443982134764674986936505488765550239053170771750299943610421088) (209638383772212776821715924488613726039249859180077936103437442968753185237065) := by simp only [q11EdgeS005G024082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P03LogH3 = N3.frac (1540203012668265895754504679362492107644519607292015) (10680172744963094967620686355733777442601753969009973) := by simp only [q11EdgeS005G024082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10680172744963094967620686355733777442601753969009973 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (41927676754442555364343184897722745207849971836015587220687488593750637047413 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47381524216441583504449 : Int) * (1540203012668265895754504679362492107644519607292015 : Int) * (41927676754442555364343184897722745207849971836015587220687488593750637047413 : Int) = (72977166342977723558315955452838259527758742844693190016852341238594674735 : Int) * 3925748932686147789065281 * 10680172744963094967620686355733777442601753969009973 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH3) = N3.frac (72977166342977723558315955452838259527758742844693190016852341238594674735) (41927676754442555364343184897722745207849971836015587220687488593750637047413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (41927676754442555364343184897722745207849971836015587220687488593750637047413 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (209638383772212776821715924488613726039249859180077936103437442968753185237065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 41927676754442555364343184897722745207849971836015587220687488593750637047413 + (72977166342977723558315955452838259527758742844693190016852341238594674735 : Int) * 5) * (209638383772212776821715924488613726039249859180077936103437442968753185237065 : Int) = (42292562586157443982134764674986936505488765550239053170771750299943610421088 : Int) * 5 * 41927676754442555364343184897722745207849971836015587220687488593750637047413 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH3)) = N3.frac (42292562586157443982134764674986936505488765550239053170771750299943610421088) (209638383772212776821715924488613726039249859180077936103437442968753185237065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (209638383772212776821715924488613726039249859180077936103437442968753185237065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (209638383772212776821715924488613726039249859180077936103437442968753185237065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (42292562586157443982134764674986936505488765550239053170771750299943610421088 : Int) * 209638383772212776821715924488613726039249859180077936103437442968753185237065 = (42292562586157443982134764674986936505488765550239053170771750299943610421088 : Int) * 209638383772212776821715924488613726039249859180077936103437442968753185237065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH3)) = q11EdgeS005G024082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 2 3 q11EdgeS005G024082P03LogH3 q11EdgeS005G024082P03LogH2 q11EdgeS005G024082P03LogH3_exact hBridge32
theorem q11EdgeS005G024082P03LogH1_exact : hsum (q11EdgeS005G024082P03LogY ^ 2) 1 5 = q11EdgeS005G024082P03LogH1 := by
  have hBridge1 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge8 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P03LogH1 = N3.frac (276333106526289174687469880808224731782244320297338508001006400783642756093889317834158093397193367267) (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265) := by simp only [q11EdgeS005G024082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P03LogH2 = N3.frac (42292562586157443982134764674986936505488765550239053170771750299943610421088) (209638383772212776821715924488613726039249859180077936103437442968753185237065) := by simp only [q11EdgeS005G024082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (209638383772212776821715924488613726039249859180077936103437442968753185237065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47381524216441583504449 : Int) * (42292562586157443982134764674986936505488765550239053170771750299943610421088 : Int) * (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 : Int) = (2003886078351390216427105890433854376651845023749986641215106775114332475356589695443837635611420512 : Int) * 3925748932686147789065281 * 209638383772212776821715924488613726039249859180077936103437442968753185237065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH2) = N3.frac (2003886078351390216427105890433854376651845023749986641215106775114332475356589695443837635611420512) (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 + (2003886078351390216427105890433854376651845023749986641215106775114332475356589695443837635611420512 : Int) * 3) * (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 : Int) = (276333106526289174687469880808224731782244320297338508001006400783642756093889317834158093397193367267 : Int) * 3 * 822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH2)) = N3.frac (276333106526289174687469880808224731782244320297338508001006400783642756093889317834158093397193367267) (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (276333106526289174687469880808224731782244320297338508001006400783642756093889317834158093397193367267 : Int) * 822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 = (276333106526289174687469880808224731782244320297338508001006400783642756093889317834158093397193367267 : Int) * 822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH2)) = q11EdgeS005G024082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 1 4 q11EdgeS005G024082P03LogH2 q11EdgeS005G024082P03LogH1 q11EdgeS005G024082P03LogH2_exact hBridge32
theorem q11EdgeS005G024082P03LogH0_exact : hsum (q11EdgeS005G024082P03LogY ^ 2) 0 6 = q11EdgeS005G024082P03LogH0 := by
  have hBridge1 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge6 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge8 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G024082P03LogH0 = N3.frac (3243936016913024023540639000468772456125212750261016116196463049097192872237795599584513471773605483832482225828383077868810348) (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465) := by simp only [q11EdgeS005G024082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G024082P03LogH1 = N3.frac (276333106526289174687469880808224731782244320297338508001006400783642756093889317834158093397193367267) (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265) := by simp only [q11EdgeS005G024082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (47381524216441583504449 : Int) * (276333106526289174687469880808224731782244320297338508001006400783642756093889317834158093397193367267 : Int) * (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 : Int) = (13093083778679902312648165995991598675206946306559561353710219291151892056632519470654894969715040763075771132490660585470883 : Int) * 3925748932686147789065281 * 822987661343813353413128324753372632216777425820765564079373882025585270855598184416142767284745840265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH1) = N3.frac (13093083778679902312648165995991598675206946306559561353710219291151892056632519470654894969715040763075771132490660585470883) (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 + (13093083778679902312648165995991598675206946306559561353710219291151892056632519470654894969715040763075771132490660585470883 : Int) * 1) * (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 : Int) = (3243936016913024023540639000468772456125212750261016116196463049097192872237795599584513471773605483832482225828383077868810348 : Int) * 1 * 3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH1)) = N3.frac (3243936016913024023540639000468772456125212750261016116196463049097192872237795599584513471773605483832482225828383077868810348) (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3243936016913024023540639000468772456125212750261016116196463049097192872237795599584513471773605483832482225828383077868810348 : Int) * 3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 = (3243936016913024023540639000468772456125212750261016116196463049097192872237795599584513471773605483832482225828383077868810348 : Int) * 3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G024082P03LogY ^ 2) * q11EdgeS005G024082P03LogH1)) = q11EdgeS005G024082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 0 5 q11EdgeS005G024082P03LogH1 q11EdgeS005G024082P03LogH0 q11EdgeS005G024082P03LogH1_exact hBridge32
theorem q11EdgeS005G024082P03LogP0_exact : (q11EdgeS005G024082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P03LogP0 := by
  have hBridge1 : q11EdgeS005G024082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G024082P03LogP1_exact : (q11EdgeS005G024082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P03LogP1 := by
  have hBridge1 : q11EdgeS005G024082P03LogP1 = N3.frac (47381524216441583504449) (3925748932686147789065281) := by simp only [q11EdgeS005G024082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge10 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (47381524216441583504449 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1 * 3925748932686147789065281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P03LogP0 * (q11EdgeS005G024082P03LogY ^ 2)) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (47381524216441583504449 : Int) * 3925748932686147789065281 = (47381524216441583504449 : Int) * 3925748932686147789065281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P03LogP0 * (q11EdgeS005G024082P03LogY ^ 2)) = q11EdgeS005G024082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 0 q11EdgeS005G024082P03LogP0 q11EdgeS005G024082P03LogP1 q11EdgeS005G024082P03LogP0_exact hBridge19
theorem q11EdgeS005G024082P03LogP2_exact : (q11EdgeS005G024082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P03LogP2 := by
  have hBridge1 : q11EdgeS005G024082P03LogP2 = N3.frac (2245008837073240213675067870465369460002793601) (15411504682486428524705175116498957348631679608961) := by simp only [q11EdgeS005G024082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P03LogP1 = N3.frac (47381524216441583504449) (3925748932686147789065281) := by simp only [q11EdgeS005G024082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge10 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge9.trans hBridge8
  have hInt11 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15411504682486428524705175116498957348631679608961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (47381524216441583504449 : Int) * (47381524216441583504449 : Int) * (15411504682486428524705175116498957348631679608961 : Int) = (2245008837073240213675067870465369460002793601 : Int) * 3925748932686147789065281 * 3925748932686147789065281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P03LogP1 * (q11EdgeS005G024082P03LogY ^ 2)) = N3.frac (2245008837073240213675067870465369460002793601) (15411504682486428524705175116498957348631679608961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15411504682486428524705175116498957348631679608961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (15411504682486428524705175116498957348631679608961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2245008837073240213675067870465369460002793601 : Int) * 15411504682486428524705175116498957348631679608961 = (2245008837073240213675067870465369460002793601 : Int) * 15411504682486428524705175116498957348631679608961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P03LogP1 * (q11EdgeS005G024082P03LogY ^ 2)) = q11EdgeS005G024082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 1 q11EdgeS005G024082P03LogP1 q11EdgeS005G024082P03LogP2 q11EdgeS005G024082P03LogP1_exact hBridge19
theorem q11EdgeS005G024082P03LogP3_exact : (q11EdgeS005G024082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P03LogP3 := by
  have hBridge1 : q11EdgeS005G024082P03LogP3 = N3.frac (106371940579911088619624018145932684302127229864072914151659612230849) (60501698058358665749412965220379141714069223428593920953372999413781583041) := by simp only [q11EdgeS005G024082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P03LogP2 = N3.frac (2245008837073240213675067870465369460002793601) (15411504682486428524705175116498957348631679608961) := by simp only [q11EdgeS005G024082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge10 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge9.trans hBridge8
  have hInt11 : (15411504682486428524705175116498957348631679608961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (60501698058358665749412965220379141714069223428593920953372999413781583041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2245008837073240213675067870465369460002793601 : Int) * (47381524216441583504449 : Int) * (60501698058358665749412965220379141714069223428593920953372999413781583041 : Int) = (106371940579911088619624018145932684302127229864072914151659612230849 : Int) * 15411504682486428524705175116498957348631679608961 * 3925748932686147789065281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P03LogP2 * (q11EdgeS005G024082P03LogY ^ 2)) = N3.frac (106371940579911088619624018145932684302127229864072914151659612230849) (60501698058358665749412965220379141714069223428593920953372999413781583041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60501698058358665749412965220379141714069223428593920953372999413781583041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (60501698058358665749412965220379141714069223428593920953372999413781583041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (106371940579911088619624018145932684302127229864072914151659612230849 : Int) * 60501698058358665749412965220379141714069223428593920953372999413781583041 = (106371940579911088619624018145932684302127229864072914151659612230849 : Int) * 60501698058358665749412965220379141714069223428593920953372999413781583041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P03LogP2 * (q11EdgeS005G024082P03LogY ^ 2)) = q11EdgeS005G024082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 2 q11EdgeS005G024082P03LogP2 q11EdgeS005G024082P03LogP3 q11EdgeS005G024082P03LogP2_exact hBridge19
theorem q11EdgeS005G024082P03LogP4_exact : (q11EdgeS005G024082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P03LogP4 := by
  have hBridge1 : q11EdgeS005G024082P03LogP4 = N3.frac (5040064678536942422853955360438221079052776124347352082335394900856691453177658724206547201) (237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521) := by simp only [q11EdgeS005G024082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P03LogP3 = N3.frac (106371940579911088619624018145932684302127229864072914151659612230849) (60501698058358665749412965220379141714069223428593920953372999413781583041) := by simp only [q11EdgeS005G024082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge10 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge9.trans hBridge8
  have hInt11 : (60501698058358665749412965220379141714069223428593920953372999413781583041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (106371940579911088619624018145932684302127229864072914151659612230849 : Int) * (47381524216441583504449 : Int) * (237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521 : Int) = (5040064678536942422853955360438221079052776124347352082335394900856691453177658724206547201 : Int) * 60501698058358665749412965220379141714069223428593920953372999413781583041 * 3925748932686147789065281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P03LogP3 * (q11EdgeS005G024082P03LogY ^ 2)) = N3.frac (5040064678536942422853955360438221079052776124347352082335394900856691453177658724206547201) (237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5040064678536942422853955360438221079052776124347352082335394900856691453177658724206547201 : Int) * 237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521 = (5040064678536942422853955360438221079052776124347352082335394900856691453177658724206547201 : Int) * 237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P03LogP3 * (q11EdgeS005G024082P03LogY ^ 2)) = q11EdgeS005G024082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 3 q11EdgeS005G024082P03LogP3 q11EdgeS005G024082P03LogP4 q11EdgeS005G024082P03LogP3_exact hBridge19
theorem q11EdgeS005G024082P03LogP5_exact : (q11EdgeS005G024082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P03LogP5 := by
  have hBridge1 : q11EdgeS005G024082P03LogP5 = N3.frac (238805946618530002282450363411179766865284080874242237031064079254335566502890089715401878526356584915927711997249) (932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401) := by simp only [q11EdgeS005G024082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P03LogP4 = N3.frac (5040064678536942422853955360438221079052776124347352082335394900856691453177658724206547201) (237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521) := by simp only [q11EdgeS005G024082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge10 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge9.trans hBridge8
  have hInt11 : (237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5040064678536942422853955360438221079052776124347352082335394900856691453177658724206547201 : Int) * (47381524216441583504449 : Int) * (932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401 : Int) = (238805946618530002282450363411179766865284080874242237031064079254335566502890089715401878526356584915927711997249 : Int) * 237514476578301112096140930664754006411768376860249802043109345461929371098296734319233121871499521 * 3925748932686147789065281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P03LogP4 * (q11EdgeS005G024082P03LogY ^ 2)) = N3.frac (238805946618530002282450363411179766865284080874242237031064079254335566502890089715401878526356584915927711997249) (932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (238805946618530002282450363411179766865284080874242237031064079254335566502890089715401878526356584915927711997249 : Int) * 932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401 = (238805946618530002282450363411179766865284080874242237031064079254335566502890089715401878526356584915927711997249 : Int) * 932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P03LogP4 * (q11EdgeS005G024082P03LogY ^ 2)) = q11EdgeS005G024082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 4 q11EdgeS005G024082P03LogP4 q11EdgeS005G024082P03LogP5 q11EdgeS005G024082P03LogP4_exact hBridge19
theorem q11EdgeS005G024082P03LogP6_exact : (q11EdgeS005G024082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P03LogP6 := by
  have hBridge1 : q11EdgeS005G024082P03LogP6 = N3.frac (11314989742736135384259528465553546889062694455060105960247754438122554464639376198070094556871654097015155550682110229983483594467260801) (3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681) := by simp only [q11EdgeS005G024082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G024082P03LogP5 = N3.frac (238805946618530002282450363411179766865284080874242237031064079254335566502890089715401878526356584915927711997249) (932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401) := by simp only [q11EdgeS005G024082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge8 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge10 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge9.trans hBridge8
  have hInt11 : (932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (238805946618530002282450363411179766865284080874242237031064079254335566502890089715401878526356584915927711997249 : Int) * (47381524216441583504449 : Int) * (3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681 : Int) = (11314989742736135384259528465553546889062694455060105960247754438122554464639376198070094556871654097015155550682110229983483594467260801 : Int) * 932422202924774638161036315865160420620492295513551675279293745975769402649686314607174192439795221665052367877602429230401 * 3925748932686147789065281 := by decide +kernel
  have hBridge15 : (q11EdgeS005G024082P03LogP5 * (q11EdgeS005G024082P03LogY ^ 2)) = N3.frac (11314989742736135384259528465553546889062694455060105960247754438122554464639376198070094556871654097015155550682110229983483594467260801) (3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11314989742736135384259528465553546889062694455060105960247754438122554464639376198070094556871654097015155550682110229983483594467260801 : Int) * 3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681 = (11314989742736135384259528465553546889062694455060105960247754438122554464639376198070094556871654097015155550682110229983483594467260801 : Int) * 3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G024082P03LogP5 * (q11EdgeS005G024082P03LogY ^ 2)) = q11EdgeS005G024082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03LogY ^ 2) 5 q11EdgeS005G024082P03LogP5 q11EdgeS005G024082P03LogP6 q11EdgeS005G024082P03LogP5_exact hBridge19
def q11EdgeS005G024082P03LogPositive : QI := ⟨((-242565767075 : Rat) / 1099511627776), ((-242565767071 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P03LogPositive_exact : logPos q11EdgeS005G024082P03LogArgument q11EdgeS005G024082P03LogK = q11EdgeS005G024082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G024082P03LogArgument q11EdgeS005G024082P03LogK q11EdgeS005G024082P03LogDown q11EdgeS005G024082P03LogUp q11EdgeS005G024082P03LogY q11EdgeS005G024082P03LogH0 q11EdgeS005G024082P03LogP6 q11EdgeS005G024082P03LogPositive
    q11EdgeS005G024082P03LogDown_exact q11EdgeS005G024082P03LogUp_exact q11EdgeS005G024082P03LogY_exact q11EdgeS005G024082P03LogH0_exact q11EdgeS005G024082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P03LogDown = N3.frac (881838652383) (1099511627776) := by simp only [q11EdgeS005G024082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P03LogUp = N3.frac (27557457887) (34359738368) := by simp only [q11EdgeS005G024082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P03LogY = N3.frac (-217672975393) (1981350280159) := by simp only [q11EdgeS005G024082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G024082P03LogH0 = N3.frac (3243936016913024023540639000468772456125212750261016116196463049097192872237795599584513471773605483832482225828383077868810348) (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465) := by simp only [q11EdgeS005G024082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P03LogP6 = N3.frac (11314989742736135384259528465553546889062694455060105960247754438122554464639376198070094556871654097015155550682110229983483594467260801) (3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681) := by simp only [q11EdgeS005G024082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (881838652383 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G024082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1981350280159 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-217672975393 : Int) * 1 < (0 : Int) * 1981350280159 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G024082P03LogY) = N3.frac (217672975393) (1981350280159) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-217672975393) (1981350280159))
  have hInt18 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-217672975393 : Int) * (3243936016913024023540639000468772456125212750261016116196463049097192872237795599584513471773605483832482225828383077868810348 : Int) * (6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935 : Int) = (-706117204785975110097379365884535222307059607114456015388009130039767014943992674392923481965253026549157762876851498749915157762387766764 : Int) * 1981350280159 * 3230842933134344121227990834472780857450005803954456554842752829806040980181163080113858576803890443069406454695892417283339465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0) = N3.frac (-706117204785975110097379365884535222307059607114456015388009130039767014943992674392923481965253026549157762876851498749915157762387766764) (6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-706117204785975110097379365884535222307059607114456015388009130039767014943992674392923481965253026549157762876851498749915157762387766764 : Int) * (6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935 : Int) = (-1412234409571950220194758731769070444614119214228912030776018260079534029887985348785846963930506053098315525753702997499830315524775533528 : Int) * 1 * 6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0)) = N3.frac (-1412234409571950220194758731769070444614119214228912030776018260079534029887985348785846963930506053098315525753702997499830315524775533528) (6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7252644466921974400278238872598897604659278976628929218507419669936154990170436115993636513193589267842316278407774935287839928117548359261083869797456131101279 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (217672975393 : Int) * (11314989742736135384259528465553546889062694455060105960247754438122554464639376198070094556871654097015155550682110229983483594467260801 : Int) * (7252644466921974400278238872598897604659278976628929218507419669936154990170436115993636513193589267842316278407774935287839928117548359261083869797456131101279 : Int) = (2462967483842650197989840939208220260106815590950575989020982087992957339099749223781381586567106801318787588931694344456508395254891251280186469793 : Int) * 1981350280159 * 3660455467944800745113587666147470484492944462901608214831182684052209558526993417937107294194133713734579540334471695925800120746618381915978807681 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) = N3.frac (2462967483842650197989840939208220260106815590950575989020982087992957339099749223781381586567106801318787588931694344456508395254891251280186469793) (7252644466921974400278238872598897604659278976628929218507419669936154990170436115993636513193589267842316278407774935287839928117548359261083869797456131101279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1981350280159 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-217672975393 : Int) * (-217672975393 : Int) * (3925748932686147789065281 : Int) = (47381524216441583504449 : Int) * 1981350280159 * 1981350280159 := by decide +kernel
  have hBridge37 : (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) = N3.frac (47381524216441583504449) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G024082P03LogY ^ 2) = (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogY) := pow_two q11EdgeS005G024082P03LogY
  have hBridge39 : (q11EdgeS005G024082P03LogY ^ 2) = N3.frac (47381524216441583504449) (3925748932686147789065281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 3925748932686147789065281 - (47381524216441583504449 : Int) * 1) * (3925748932686147789065281 : Int) = (3878367408469706205560832 : Int) * 1 * 3925748932686147789065281 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2)) = N3.frac (3878367408469706205560832) (3925748932686147789065281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7252644466921974400278238872598897604659278976628929218507419669936154990170436115993636513193589267842316278407774935287839928117548359261083869797456131101279 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3925748932686147789065281 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (7165109233432762950556928491041713667463307733424352881852003345774275037691532892421048363661208607052717564535718784524193839983148514533837201360161748287488 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3878367408469706205560832 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (2462967483842650197989840939208220260106815590950575989020982087992957339099749223781381586567106801318787588931694344456508395254891251280186469793 : Int) * 3925748932686147789065281 * (7165109233432762950556928491041713667463307733424352881852003345774275037691532892421048363661208607052717564535718784524193839983148514533837201360161748287488 : Int) = (2462967483842650197989840939208220260106815590950575989020982087992957339099749223781381586567106801318787588931694344456508395254891251280186469793 : Int) * 7252644466921974400278238872598897604659278976628929218507419669936154990170436115993636513193589267842316278407774935287839928117548359261083869797456131101279 * (3878367408469706205560832 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2))) = N3.frac (2462967483842650197989840939208220260106815590950575989020982087992957339099749223781381586567106801318787588931694344456508395254891251280186469793) (7165109233432762950556928491041713667463307733424352881852003345774275037691532892421048363661208607052717564535718784524193839983148514533837201360161748287488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (7165109233432762950556928491041713667463307733424352881852003345774275037691532892421048363661208607052717564535718784524193839983148514533837201360161748287488 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (3582554616716381475278464245520856833731653866712176440926001672887137518845766446210524181830604303526358782267859392262096919991574257266918600680080874143744 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (2462967483842650197989840939208220260106815590950575989020982087992957339099749223781381586567106801318787588931694344456508395254891251280186469793 : Int) * (3582554616716381475278464245520856833731653866712176440926001672887137518845766446210524181830604303526358782267859392262096919991574257266918600680080874143744 : Int) = (2462967483842650197989840939208220260106815590950575989020982087992957339099749223781381586567106801318787588931694344456508395254891251280186469793 : Int) * 1 * 7165109233432762950556928491041713667463307733424352881852003345774275037691532892421048363661208607052717564535718784524193839983148514533837201360161748287488 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2)))) = N3.frac (2462967483842650197989840939208220260106815590950575989020982087992957339099749223781381586567106801318787588931694344456508395254891251280186469793) (3582554616716381475278464245520856833731653866712176440926001672887137518845766446210524181830604303526358782267859392262096919991574257266918600680080874143744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G024082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G024082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G024082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G024082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((27557457887 : Int) * 1099511627776 - (881838652383 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G024082P03LogUp - q11EdgeS005G024082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (881838652383 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (881838652383 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (881838652383 : Int) = (1 : Int) * 1099511627776 * (881838652383 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P03LogUp - q11EdgeS005G024082P03LogDown) / q11EdgeS005G024082P03LogDown) = N3.frac (1) (881838652383) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3582554616716381475278464245520856833731653866712176440926001672887137518845766446210524181830604303526358782267859392262096919991574257266918600680080874143744 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1412234409571950220194758731769070444614119214228912030776018260079534029887985348785846963930506053098315525753702997499830315524775533528 : Int) * 3582554616716381475278464245520856833731653866712176440926001672887137518845766446210524181830604303526358782267859392262096919991574257266918600680080874143744 - (2462967483842650197989840939208220260106815590950575989020982087992957339099749223781381586567106801318787588931694344456508395254891251280186469793 : Int) * 6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935) * (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 : Int) = (-304286883734465477530404883575238725735461778192633024701831090995462422733949347892026105612698408997053800629005410392896117536722221892935699257891652527513377 : Int) * 6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935 * 3582554616716381475278464245520856833731653866712176440926001672887137518845766446210524181830604303526358782267859392262096919991574257266918600680080874143744 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2))))) = N3.frac (-304286883734465477530404883575238725735461778192633024701831090995462422733949347892026105612698408997053800629005410392896117536722221892935699257891652527513377) (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G024082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-304286883734465477530404883575238725735461778192633024701831090995462422733949347892026105612698408997053800629005410392896117536722221892935699257891652527513377 : Int) * 1 + (0 : Int) * 1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440) * (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 : Int) = (-304286883734465477530404883575238725735461778192633024701831090995462422733949347892026105612698408997053800629005410392896117536722221892935699257891652527513377 : Int) * 1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2))))) + ((q11EdgeS005G024082P03LogK : Rat) * L2.lo)) = N3.frac (-304286883734465477530404883575238725735461778192633024701831090995462422733949347892026105612698408997053800629005410392896117536722221892935699257891652527513377) (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3582554616716381475278464245520856833731653866712176440926001672887137518845766446210524181830604303526358782267859392262096919991574257266918600680080874143744 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1412234409571950220194758731769070444614119214228912030776018260079534029887985348785846963930506053098315525753702997499830315524775533528 : Int) * 3582554616716381475278464245520856833731653866712176440926001672887137518845766446210524181830604303526358782267859392262096919991574257266918600680080874143744 + (2462967483842650197989840939208220260106815590950575989020982087992957339099749223781381586567106801318787588931694344456508395254891251280186469793 : Int) * 6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935) * (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 : Int) = (-304286883732568992567846042922786548212271448592350776696799147483916266526194770740919298710386745175397128391989943949418712891490710428589432994405908945772767 : Int) * 6401431550715458028579794298995328546968381242001338525014282267526989341712582435358061052768893348176711118893549382130868382660851174935 * 3582554616716381475278464245520856833731653866712176440926001672887137518845766446210524181830604303526358782267859392262096919991574257266918600680080874143744 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2))))) = N3.frac (-304286883732568992567846042922786548212271448592350776696799147483916266526194770740919298710386745175397128391989943949418712891490710428589432994405908945772767) (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (881838652383 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-304286883732568992567846042922786548212271448592350776696799147483916266526194770740919298710386745175397128391989943949418712891490710428589432994405908945772767 : Int) * 881838652383 + (1 : Int) * 1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440) * (51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720 : Int) = (-11269884582629810848813855111095722546469382058711780818158020801448674296117362436024838189199170578467110811578294925171649738785969109347955584735177994032781 : Int) * 1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 * 881838652383 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2))))) + ((q11EdgeS005G024082P03LogUp - q11EdgeS005G024082P03LogDown) / q11EdgeS005G024082P03LogDown)) = N3.frac (-11269884582629810848813855111095722546469382058711780818158020801448674296117362436024838189199170578467110811578294925171649738785969109347955584735177994032781) (51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G024082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-11269884582629810848813855111095722546469382058711780818158020801448674296117362436024838189199170578467110811578294925171649738785969109347955584735177994032781 : Int) * 1 + (0 : Int) * 51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720) * (51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720 : Int) = (-11269884582629810848813855111095722546469382058711780818158020801448674296117362436024838189199170578467110811578294925171649738785969109347955584735177994032781 : Int) * 51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2))))) + ((q11EdgeS005G024082P03LogUp - q11EdgeS005G024082P03LogDown) / q11EdgeS005G024082P03LogDown)) + ((q11EdgeS005G024082P03LogK : Rat) * L2.hi)) = N3.frac (-11269884582629810848813855111095722546469382058711780818158020801448674296117362436024838189199170578467110811578294925171649738785969109347955584735177994032781) (51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 : Nat) := by decide +kernel
  have hInt114 : (-242565767075 : Int) * 1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 ≤ (-304286883734465477530404883575238725735461778192633024701831090995462422733949347892026105612698408997053800629005410392896117536722221892935699257891652527513377 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-304286883734465477530404883575238725735461778192633024701831090995462422733949347892026105612698408997053800629005410392896117536722221892935699257891652527513377 : Int) * 1099511627776 < ((-242565767075 : Int)+1) * 1379283527435806867982208734525529880986686738684187929756510644061547944755620081791051810004782656857648131173125866020907314196756089047763661261831136545341440 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2))))) + ((q11EdgeS005G024082P03LogK : Rat) * L2.lo))) = N3.frac (-242565767075) 1099511627776 := root129_rdn_cert (-242565767075 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720 : Nat) := by decide +kernel
  have hInt118 : ((-242565767071 : Int)-1) * 51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720 < (-11269884582629810848813855111095722546469382058711780818158020801448674296117362436024838189199170578467110811578294925171649738785969109347955584735177994032781 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-11269884582629810848813855111095722546469382058711780818158020801448674296117362436024838189199170578467110811578294925171649738785969109347955584735177994032781 : Int) * 1099511627776 ≤ (-242565767071 : Int) * 51084575090215069184526249426871477073580990321636589990981875705983257213171114140409326296473431735468449302708365408181752377657632927694950417104856909086720 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2))))) + ((q11EdgeS005G024082P03LogUp - q11EdgeS005G024082P03LogDown) / q11EdgeS005G024082P03LogDown)) + ((q11EdgeS005G024082P03LogK : Rat) * L2.hi))) = N3.frac (-242565767071) 1099511627776 := root129_rup_cert (-242565767071 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G024082P03LogPositive.lo = N3.frac (-242565767075) (1099511627776) := by simp only [q11EdgeS005G024082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G024082P03LogPositive.hi = N3.frac (-242565767071) (1099511627776) := by simp only [q11EdgeS005G024082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-242565767075 : Int) * 1099511627776 = (-242565767075 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2))))) + ((q11EdgeS005G024082P03LogK : Rat) * L2.lo))) = q11EdgeS005G024082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-242565767071 : Int) * 1099511627776 = (-242565767071 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G024082P03LogY * q11EdgeS005G024082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G024082P03LogY) * q11EdgeS005G024082P03LogP6) / ((1 : Rat) - (q11EdgeS005G024082P03LogY ^ 2))))) + ((q11EdgeS005G024082P03LogUp - q11EdgeS005G024082P03LogDown) / q11EdgeS005G024082P03LogDown)) + ((q11EdgeS005G024082P03LogK : Rat) * L2.hi))) = q11EdgeS005G024082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G024082P03LogValue : QI := ⟨((-242565767075 : Rat) / 1099511627776), ((-242565767071 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G024082P03LogValue_exact : logI q11EdgeS005G024082P03LogArgument = q11EdgeS005G024082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G024082P03LogArgument q11EdgeS005G024082P03LogK q11EdgeS005G024082P03LogPositive q11EdgeS005G024082P03LogValue q11EdgeS005G024082P03LogK_exact q11EdgeS005G024082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P03LogArgument = N3.frac (65921805097709205073837851176882392404786721) (82193937669921841921187418904516522126562500) := by simp only [q11EdgeS005G024082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (82193937669921841921187418904516522126562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 82193937669921841921187418904516522126562500 < (65921805097709205073837851176882392404786721 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G024082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P03LogPositive.lo = N3.frac (-242565767075) (1099511627776) := by simp only [q11EdgeS005G024082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G024082P03LogPositive.hi = N3.frac (-242565767071) (1099511627776) := by simp only [q11EdgeS005G024082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G024082P03LogValue.lo = N3.frac (-242565767075) (1099511627776) := by simp only [q11EdgeS005G024082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G024082P03LogValue.hi = N3.frac (-242565767071) (1099511627776) := by simp only [q11EdgeS005G024082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-242565767075 : Int) * 1099511627776 = (-242565767075 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G024082P03LogPositive.lo = q11EdgeS005G024082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-242565767071 : Int) * 1099511627776 = (-242565767071 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G024082P03LogPositive.hi = q11EdgeS005G024082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G024082P03AtanMagnitude : Rat := ((3832280821036002604689 : Rat) / 7157892762987500000000)
def q11EdgeS005G024082P03AtanReduced : Rat := ((3832280821036002604689 : Rat) / 7157892762987500000000)
def q11EdgeS005G024082P03AtanRatio : Rat := ((506668879084505209378 : Rat) / 18148066347011002604689)
def q11EdgeS005G024082P03AtanDown : Rat := ((30696841929 : Rat) / 1099511627776)
def q11EdgeS005G024082P03AtanUp : Rat := ((15348420965 : Rat) / 549755813888)
def q11EdgeS005G024082P03AtanIndex : Nat := 2
theorem q11EdgeS005G024082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G024082P03AtanArgument = q11EdgeS005G024082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G024082P03AtanArgument = N3.frac (-3832280821036002604689) (7157892762987500000000) := by simp only [q11EdgeS005G024082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (7157892762987500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-3832280821036002604689 : Int) * 1 < (0 : Int) * 7157892762987500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G024082P03AtanArgument) = N3.frac (3832280821036002604689) (7157892762987500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-3832280821036002604689) (7157892762987500000000))
  have hBridge8 : q11EdgeS005G024082P03AtanMagnitude = N3.frac (3832280821036002604689) (7157892762987500000000) := by simp only [q11EdgeS005G024082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3832280821036002604689 : Int) * 7157892762987500000000 = (3832280821036002604689 : Int) * 7157892762987500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G024082P03AtanArgument) = q11EdgeS005G024082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G024082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G024082P03AtanMagnitude = q11EdgeS005G024082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G024082P03AtanMagnitude = N3.frac (3832280821036002604689) (7157892762987500000000) := by simp only [q11EdgeS005G024082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (7157892762987500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (3832280821036002604689 : Int) * 1 ≤ (1 : Int) * 7157892762987500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G024082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G024082P03AtanReduced = N3.frac (3832280821036002604689) (7157892762987500000000) := by simp only [q11EdgeS005G024082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3832280821036002604689 : Int) * 7157892762987500000000 = (3832280821036002604689 : Int) * 7157892762987500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G024082P03AtanMagnitude = q11EdgeS005G024082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G024082P03AtanIndex_exact : atIdx q11EdgeS005G024082P03AtanReduced = q11EdgeS005G024082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G024082P03AtanReduced = N3.frac (3832280821036002604689) (7157892762987500000000) := by simp only [q11EdgeS005G024082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (7157892762987500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 7157892762987500000000 ≤ (3832280821036002604689 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (7157892762987500000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 7157892762987500000000 ≤ (3832280821036002604689 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G024082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7157892762987500000000 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (3832280821036002604689 : Int) * 8 < (5 : Int) * 7157892762987500000000 := by decide +kernel
  have hBridge37 : q11EdgeS005G024082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G024082P03AtanIndex]
theorem q11EdgeS005G024082P03AtanRatio_exact : (q11EdgeS005G024082P03AtanReduced - (q11EdgeS005G024082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G024082P03AtanReduced * ((q11EdgeS005G024082P03AtanIndex : Rat) / 4)) = q11EdgeS005G024082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G024082P03AtanReduced = N3.frac (3832280821036002604689) (7157892762987500000000) := by simp only [q11EdgeS005G024082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G024082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G024082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G024082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G024082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((3832280821036002604689 : Int) * 2 - (1 : Int) * 7157892762987500000000) * (7157892762987500000000 : Int) = (253334439542252604689 : Int) * 7157892762987500000000 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G024082P03AtanReduced - ((q11EdgeS005G024082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (253334439542252604689) (7157892762987500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3832280821036002604689 : Int) * (1 : Int) * (14315785525975000000000 : Int) = (3832280821036002604689 : Int) * 7157892762987500000000 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G024082P03AtanReduced * ((q11EdgeS005G024082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3832280821036002604689) (14315785525975000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 14315785525975000000000 + (3832280821036002604689 : Int) * 1) * (14315785525975000000000 : Int) = (18148066347011002604689 : Int) * 1 * 14315785525975000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G024082P03AtanReduced * ((q11EdgeS005G024082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (18148066347011002604689) (14315785525975000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7157892762987500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (14315785525975000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (18148066347011002604689 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (18148066347011002604689 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (253334439542252604689 : Int) * 14315785525975000000000 * (18148066347011002604689 : Int) = (506668879084505209378 : Int) * 7157892762987500000000 * (18148066347011002604689 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G024082P03AtanReduced - ((q11EdgeS005G024082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P03AtanReduced * ((q11EdgeS005G024082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (506668879084505209378) (18148066347011002604689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G024082P03AtanRatio = N3.frac (506668879084505209378) (18148066347011002604689) := by simp only [q11EdgeS005G024082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (18148066347011002604689 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (18148066347011002604689 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (506668879084505209378 : Int) * 18148066347011002604689 = (506668879084505209378 : Int) * 18148066347011002604689 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G024082P03AtanReduced - ((q11EdgeS005G024082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G024082P03AtanReduced * ((q11EdgeS005G024082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G024082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G024082P03AtanDown_exact : rdn q11EdgeS005G024082P03AtanRatio = q11EdgeS005G024082P03AtanDown := by
  have hBridge1 : q11EdgeS005G024082P03AtanRatio = N3.frac (506668879084505209378) (18148066347011002604689) := by simp only [q11EdgeS005G024082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18148066347011002604689 : Nat) := by decide +kernel
  have hInt3 : (30696841929 : Int) * 18148066347011002604689 ≤ (506668879084505209378 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (506668879084505209378 : Int) * 1099511627776 < ((30696841929 : Int)+1) * 18148066347011002604689 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G024082P03AtanRatio) = N3.frac (30696841929) 1099511627776 := root129_rdn_cert (30696841929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30696841929 : Int) * 1099511627776 = (30696841929 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G024082P03AtanRatio) = q11EdgeS005G024082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G024082P03AtanUp_exact : rup q11EdgeS005G024082P03AtanRatio = q11EdgeS005G024082P03AtanUp := by
  have hBridge1 : q11EdgeS005G024082P03AtanRatio = N3.frac (506668879084505209378) (18148066347011002604689) := by simp only [q11EdgeS005G024082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (18148066347011002604689 : Nat) := by decide +kernel
  have hInt3 : ((30696841930 : Int)-1) * 18148066347011002604689 < (506668879084505209378 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (506668879084505209378 : Int) * 1099511627776 ≤ (30696841930 : Int) * 18148066347011002604689 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G024082P03AtanRatio) = N3.frac (30696841930) 1099511627776 := root129_rup_cert (30696841930 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G024082P03AtanUp = N3.frac (15348420965) (549755813888) := by simp only [q11EdgeS005G024082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (30696841930 : Int) * 549755813888 = (15348420965 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G024082P03AtanRatio) = q11EdgeS005G024082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G024082P03AtanH0 : Rat := ((993908023155139999473312492802292941047128612194729278810181341333113902464710004201990408208229742644402772527888874312877 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G024082P03AtanH1 : Rat := ((821970632512682621277796098341262822601484746588253370282005040253512373696861923946596734921138089 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G024082P03AtanH2 : Rat := ((135971525676207449159184033376921212665900685923921233828802948033128718477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G024082P03AtanH3 : Rat := ((16066778027320590253888957920395995982103678359655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G024082P03AtanH4 : Rat := ((13289703350821194809798567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G024082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G024082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G024082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G024082P03AtanP1 : Rat := ((942296104414012441041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G024082P03AtanP2 : Rat := ((887921948393823436572334309864727501163681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G024082P03AtanP3 : Rat := ((836685392995199615254409404553529052962803991859883738903031921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G024082P03AtanP4 : Rat := ((788405386439483650093819945838292343875653722413459615107209773331641925209153469761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G024082P03AtanP5 : Rat := ((742911324340949513824789315039864994091902585422241256662897940845537525223130076394250493636946588861201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G024082P03AtanP6 : Rat := ((700042446851531625405191698957236589315971704621978763584153895372598257950070612020918799276820019508250994341068046344950241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G024082P03AtanH6_exact : hsum (-q11EdgeS005G024082P03AtanDown ^ 2) 6 0 = q11EdgeS005G024082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge8 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (-942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G024082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G024082P03AtanH5_exact : hsum (-q11EdgeS005G024082P03AtanDown ^ 2) 5 1 = q11EdgeS005G024082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge8 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (-942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G024082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-942296104414012441041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH6)) = q11EdgeS005G024082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P03AtanDown ^ 2) 5 0 q11EdgeS005G024082P03AtanH6 q11EdgeS005G024082P03AtanH5 q11EdgeS005G024082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23ec093a4cb7ad5c : q11EdgeS005G024082P03AtanH4 = N3.frac (13289703350821194809798567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanH4_exact : hsum (-q11EdgeS005G024082P03AtanDown ^ 2) 4 2 = q11EdgeS005G024082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge8 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (-942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P03AtanH4 = N3.frac (13289703350821194809798567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23ec093a4cb7ad5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G024082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-942296104414012441041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-942296104414012441041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH5) = N3.frac (-942296104414012441041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-942296104414012441041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289703350821194809798567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH5)) = N3.frac (13289703350821194809798567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289703350821194809798567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289703350821194809798567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH5)) = q11EdgeS005G024082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P03AtanDown ^ 2) 4 1 q11EdgeS005G024082P03AtanH5 q11EdgeS005G024082P03AtanH4 q11EdgeS005G024082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0393f560e38ac7f0 : q11EdgeS005G024082P03AtanH3 = N3.frac (16066778027320590253888957920395995982103678359655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanH3_exact : hsum (-q11EdgeS005G024082P03AtanDown ^ 2) 3 3 = q11EdgeS005G024082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge8 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (-942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P03AtanH3 = N3.frac (16066778027320590253888957920395995982103678359655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0393f560e38ac7f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P03AtanH4 = N3.frac (13289703350821194809798567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23ec093a4cb7ad5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-942296104414012441041 : Int) * (13289703350821194809798567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1391426188477406621653605640445319158797087583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH4) = N3.frac (-1391426188477406621653605640445319158797087583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1391426188477406621653605640445319158797087583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16066778027320590253888957920395995982103678359655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH4)) = N3.frac (16066778027320590253888957920395995982103678359655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16066778027320590253888957920395995982103678359655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16066778027320590253888957920395995982103678359655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH4)) = q11EdgeS005G024082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P03AtanDown ^ 2) 3 2 q11EdgeS005G024082P03AtanH4 q11EdgeS005G024082P03AtanH3 q11EdgeS005G024082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_790b91b0416f20e7 : q11EdgeS005G024082P03AtanH2 = N3.frac (135971525676207449159184033376921212665900685923921233828802948033128718477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanH2_exact : hsum (-q11EdgeS005G024082P03AtanDown ^ 2) 2 4 = q11EdgeS005G024082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge8 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (-942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P03AtanH2 = N3.frac (135971525676207449159184033376921212665900685923921233828802948033128718477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_790b91b0416f20e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P03AtanH3 = N3.frac (16066778027320590253888957920395995982103678359655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0393f560e38ac7f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-942296104414012441041 : Int) * (16066778027320590253888957920395995982103678359655 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-15139662345628843745974836056702610563114827100285189312145893280600855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH3) = N3.frac (-15139662345628843745974836056702610563114827100285189312145893280600855) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-15139662345628843745974836056702610563114827100285189312145893280600855 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135971525676207449159184033376921212665900685923921233828802948033128718477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH3)) = N3.frac (135971525676207449159184033376921212665900685923921233828802948033128718477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135971525676207449159184033376921212665900685923921233828802948033128718477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135971525676207449159184033376921212665900685923921233828802948033128718477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH3)) = q11EdgeS005G024082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P03AtanDown ^ 2) 2 3 q11EdgeS005G024082P03AtanH3 q11EdgeS005G024082P03AtanH2 q11EdgeS005G024082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_81c997573c6146b8 : q11EdgeS005G024082P03AtanH1 = N3.frac (821970632512682621277796098341262822601484746588253370282005040253512373696861923946596734921138089) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanH1_exact : hsum (-q11EdgeS005G024082P03AtanDown ^ 2) 1 5 = q11EdgeS005G024082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge8 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (-942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P03AtanH1 = N3.frac (821970632512682621277796098341262822601484746588253370282005040253512373696861923946596734921138089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81c997573c6146b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P03AtanH2 = N3.frac (135971525676207449159184033376921212665900685923921233828802948033128718477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_790b91b0416f20e7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-942296104414012441041 : Int) * (135971525676207449159184033376921212665900685923921233828802948033128718477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-128125438955920148095752844671580506852164839685982049201992919347406909561562604081222849814557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH2) = N3.frac (-128125438955920148095752844671580506852164839685982049201992919347406909561562604081222849814557) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-128125438955920148095752844671580506852164839685982049201992919347406909561562604081222849814557 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821970632512682621277796098341262822601484746588253370282005040253512373696861923946596734921138089 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH2)) = N3.frac (821970632512682621277796098341262822601484746588253370282005040253512373696861923946596734921138089) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821970632512682621277796098341262822601484746588253370282005040253512373696861923946596734921138089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821970632512682621277796098341262822601484746588253370282005040253512373696861923946596734921138089 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH2)) = q11EdgeS005G024082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P03AtanDown ^ 2) 1 4 q11EdgeS005G024082P03AtanH2 q11EdgeS005G024082P03AtanH1 q11EdgeS005G024082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9036e3d2b07fcf6f : q11EdgeS005G024082P03AtanH0 = N3.frac (993908023155139999473312492802292941047128612194729278810181341333113902464710004201990408208229742644402772527888874312877) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanH0_exact : hsum (-q11EdgeS005G024082P03AtanDown ^ 2) 0 6 = q11EdgeS005G024082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge8 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (-942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G024082P03AtanH0 = N3.frac (993908023155139999473312492802292941047128612194729278810181341333113902464710004201990408208229742644402772527888874312877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9036e3d2b07fcf6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G024082P03AtanH1 = N3.frac (821970632512682621277796098341262822601484746588253370282005040253512373696861923946596734921138089) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81c997573c6146b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-942296104414012441041 : Int) * (821970632512682621277796098341262822601484746588253370282005040253512373696861923946596734921138089 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-258179908319807544216388418866630569808118044521773629622510935035432011773855730423052804623322458419948681618910636883 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH1) = N3.frac (-258179908319807544216388418866630569808118044521773629622510935035432011773855730423052804623322458419948681618910636883) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-258179908319807544216388418866630569808118044521773629622510935035432011773855730423052804623322458419948681618910636883 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993908023155139999473312492802292941047128612194729278810181341333113902464710004201990408208229742644402772527888874312877 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH1)) = N3.frac (993908023155139999473312492802292941047128612194729278810181341333113902464710004201990408208229742644402772527888874312877) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993908023155139999473312492802292941047128612194729278810181341333113902464710004201990408208229742644402772527888874312877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993908023155139999473312492802292941047128612194729278810181341333113902464710004201990408208229742644402772527888874312877 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G024082P03AtanDown ^ 2)) * q11EdgeS005G024082P03AtanH1)) = q11EdgeS005G024082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G024082P03AtanDown ^ 2) 0 5 q11EdgeS005G024082P03AtanH1 q11EdgeS005G024082P03AtanH0 q11EdgeS005G024082P03AtanH1_exact hBridge33
theorem q11EdgeS005G024082P03AtanP0_exact : (q11EdgeS005G024082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G024082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G024082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G024082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab80aa97d779aa22 : q11EdgeS005G024082P03AtanP1 = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanP1_exact : (q11EdgeS005G024082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G024082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G024082P03AtanP1 = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab80aa97d779aa22
  have hBridge2 : q11EdgeS005G024082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G024082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge10 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (942296104414012441041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P03AtanP0 * (q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (942296104414012441041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (942296104414012441041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P03AtanP0 * (q11EdgeS005G024082P03AtanDown ^ 2)) = q11EdgeS005G024082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03AtanDown ^ 2) 0 q11EdgeS005G024082P03AtanP0 q11EdgeS005G024082P03AtanP1 q11EdgeS005G024082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_036752126a236016 : q11EdgeS005G024082P03AtanP2 = N3.frac (887921948393823436572334309864727501163681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanP2_exact : (q11EdgeS005G024082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G024082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G024082P03AtanP2 = N3.frac (887921948393823436572334309864727501163681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_036752126a236016
  have hBridge2 : q11EdgeS005G024082P03AtanP1 = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab80aa97d779aa22
  have hBridge3 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge10 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (942296104414012441041 : Int) * (942296104414012441041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (887921948393823436572334309864727501163681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P03AtanP1 * (q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (887921948393823436572334309864727501163681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (887921948393823436572334309864727501163681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (887921948393823436572334309864727501163681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P03AtanP1 * (q11EdgeS005G024082P03AtanDown ^ 2)) = q11EdgeS005G024082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03AtanDown ^ 2) 1 q11EdgeS005G024082P03AtanP1 q11EdgeS005G024082P03AtanP2 q11EdgeS005G024082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2397d496c712f2de : q11EdgeS005G024082P03AtanP3 = N3.frac (836685392995199615254409404553529052962803991859883738903031921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanP3_exact : (q11EdgeS005G024082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G024082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G024082P03AtanP3 = N3.frac (836685392995199615254409404553529052962803991859883738903031921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2397d496c712f2de
  have hBridge2 : q11EdgeS005G024082P03AtanP2 = N3.frac (887921948393823436572334309864727501163681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_036752126a236016
  have hBridge3 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge10 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (887921948393823436572334309864727501163681 : Int) * (942296104414012441041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (836685392995199615254409404553529052962803991859883738903031921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P03AtanP2 * (q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (836685392995199615254409404553529052962803991859883738903031921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (836685392995199615254409404553529052962803991859883738903031921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (836685392995199615254409404553529052962803991859883738903031921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P03AtanP2 * (q11EdgeS005G024082P03AtanDown ^ 2)) = q11EdgeS005G024082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03AtanDown ^ 2) 2 q11EdgeS005G024082P03AtanP2 q11EdgeS005G024082P03AtanP3 q11EdgeS005G024082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a6f1658d9225d582 : q11EdgeS005G024082P03AtanP4 = N3.frac (788405386439483650093819945838292343875653722413459615107209773331641925209153469761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanP4_exact : (q11EdgeS005G024082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G024082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G024082P03AtanP4 = N3.frac (788405386439483650093819945838292343875653722413459615107209773331641925209153469761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6f1658d9225d582
  have hBridge2 : q11EdgeS005G024082P03AtanP3 = N3.frac (836685392995199615254409404553529052962803991859883738903031921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2397d496c712f2de
  have hBridge3 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge10 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (836685392995199615254409404553529052962803991859883738903031921 : Int) * (942296104414012441041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (788405386439483650093819945838292343875653722413459615107209773331641925209153469761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P03AtanP3 * (q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (788405386439483650093819945838292343875653722413459615107209773331641925209153469761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (788405386439483650093819945838292343875653722413459615107209773331641925209153469761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (788405386439483650093819945838292343875653722413459615107209773331641925209153469761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P03AtanP3 * (q11EdgeS005G024082P03AtanDown ^ 2)) = q11EdgeS005G024082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03AtanDown ^ 2) 3 q11EdgeS005G024082P03AtanP3 q11EdgeS005G024082P03AtanP4 q11EdgeS005G024082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9c48465535cc32c3 : q11EdgeS005G024082P03AtanP5 = N3.frac (742911324340949513824789315039864994091902585422241256662897940845537525223130076394250493636946588861201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanP5_exact : (q11EdgeS005G024082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G024082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G024082P03AtanP5 = N3.frac (742911324340949513824789315039864994091902585422241256662897940845537525223130076394250493636946588861201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c48465535cc32c3
  have hBridge2 : q11EdgeS005G024082P03AtanP4 = N3.frac (788405386439483650093819945838292343875653722413459615107209773331641925209153469761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6f1658d9225d582
  have hBridge3 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge10 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (788405386439483650093819945838292343875653722413459615107209773331641925209153469761 : Int) * (942296104414012441041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (742911324340949513824789315039864994091902585422241256662897940845537525223130076394250493636946588861201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P03AtanP4 * (q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (742911324340949513824789315039864994091902585422241256662897940845537525223130076394250493636946588861201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (742911324340949513824789315039864994091902585422241256662897940845537525223130076394250493636946588861201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (742911324340949513824789315039864994091902585422241256662897940845537525223130076394250493636946588861201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P03AtanP4 * (q11EdgeS005G024082P03AtanDown ^ 2)) = q11EdgeS005G024082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03AtanDown ^ 2) 4 q11EdgeS005G024082P03AtanP4 q11EdgeS005G024082P03AtanP5 q11EdgeS005G024082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7055cb3e0e5a6c59 : q11EdgeS005G024082P03AtanP6 = N3.frac (700042446851531625405191698957236589315971704621978763584153895372598257950070612020918799276820019508250994341068046344950241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanP6_exact : (q11EdgeS005G024082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G024082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G024082P03AtanP6 = N3.frac (700042446851531625405191698957236589315971704621978763584153895372598257950070612020918799276820019508250994341068046344950241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7055cb3e0e5a6c59
  have hBridge2 : q11EdgeS005G024082P03AtanP5 = N3.frac (742911324340949513824789315039864994091902585422241256662897940845537525223130076394250493636946588861201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9c48465535cc32c3
  have hBridge3 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30696841929 : Int) * (30696841929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (942296104414012441041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G024082P03AtanDown ^ 2) = (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanDown) := pow_two q11EdgeS005G024082P03AtanDown
  have hBridge10 : (q11EdgeS005G024082P03AtanDown ^ 2) = N3.frac (942296104414012441041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (742911324340949513824789315039864994091902585422241256662897940845537525223130076394250493636946588861201 : Int) * (942296104414012441041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (700042446851531625405191698957236589315971704621978763584153895372598257950070612020918799276820019508250994341068046344950241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G024082P03AtanP5 * (q11EdgeS005G024082P03AtanDown ^ 2)) = N3.frac (700042446851531625405191698957236589315971704621978763584153895372598257950070612020918799276820019508250994341068046344950241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (700042446851531625405191698957236589315971704621978763584153895372598257950070612020918799276820019508250994341068046344950241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (700042446851531625405191698957236589315971704621978763584153895372598257950070612020918799276820019508250994341068046344950241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G024082P03AtanP5 * (q11EdgeS005G024082P03AtanDown ^ 2)) = q11EdgeS005G024082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G024082P03AtanDown ^ 2) 5 q11EdgeS005G024082P03AtanP5 q11EdgeS005G024082P03AtanP6 q11EdgeS005G024082P03AtanP5_exact hBridge19
def q11EdgeS005G024082P03AtanSeries : QI := ⟨((36884130280316893595897314541919984346164242079980974677310373049172645931350704114396673427954983419787082271576272295102808107772596506915914348380599391603 : Rat) / (385 * 2 ^ 520)), ((36884130281518766789041787020050801166418292632486615669845875766245692270022008994142739732269135543830196861204626295317100223364230614890633683732562668173 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS005G024082P03AtanShifted : QI := ⟨((61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739 : Rat) / (36716461181640625 * 2 ^ 520)), ((12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS005G024082P03AtanPositive : QI := ⟨((61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739 : Rat) / (36716461181640625 * 2 ^ 520)), ((12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS005G024082P03AtanValue : QI := ⟨((-135118701851 : Rat) / 274877906944), ((-270237403701 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9cde95d0a10226f9 : q11EdgeS005G024082P03AtanSeries.lo = N3.frac (36884130280316893595897314541919984346164242079980974677310373049172645931350704114396673427954983419787082271576272295102808107772596506915914348380599391603) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03fda215b444f539 : q11EdgeS005G024082P03AtanSeries.hi = N3.frac (36884130281518766789041787020050801166418292632486615669845875766245692270022008994142739732269135543830196861204626295317100223364230614890633683732562668173) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanSeries_exact : atser q11EdgeS005G024082P03AtanRatio = q11EdgeS005G024082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G024082P03AtanRatio q11EdgeS005G024082P03AtanDown q11EdgeS005G024082P03AtanUp q11EdgeS005G024082P03AtanH0 q11EdgeS005G024082P03AtanP6 q11EdgeS005G024082P03AtanSeries
    q11EdgeS005G024082P03AtanDown_exact q11EdgeS005G024082P03AtanUp_exact q11EdgeS005G024082P03AtanH0_exact q11EdgeS005G024082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P03AtanDown = N3.frac (30696841929) (1099511627776) := by simp only [q11EdgeS005G024082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G024082P03AtanUp = N3.frac (15348420965) (549755813888) := by simp only [q11EdgeS005G024082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G024082P03AtanH0 = N3.frac (993908023155139999473312492802292941047128612194729278810181341333113902464710004201990408208229742644402772527888874312877) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9036e3d2b07fcf6f
  have hBridge7 : q11EdgeS005G024082P03AtanP6 = N3.frac (700042446851531625405191698957236589315971704621978763584153895372598257950070612020918799276820019508250994341068046344950241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7055cb3e0e5a6c59
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30696841929 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G024082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (30696841929 : Int) * (993908023155139999473312492802292941047128612194729278810181341333113902464710004201990408208229742644402772527888874312877 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (30509837478758204407697416845572936660076222747874746438584305830727791597311526499813425347942212526871582364897948518860133758219733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanH0) = N3.frac (30509837478758204407697416845572936660076222747874746438584305830727791597311526499813425347942212526871582364897948518860133758219733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30696841929 : Int) * (700042446851531625405191698957236589315971704621978763584153895372598257950070612020918799276820019508250994341068046344950241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21489092334591850036607610158833245712887473651817560804937633615462253282314085151594431622745023652627477084544839331683783755347454889 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanP6) = N3.frac (21489092334591850036607610158833245712887473651817560804937633615462253282314085151594431622745023652627477084544839331683783755347454889) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (21489092334591850036607610158833245712887473651817560804937633615462253282314085151594431622745023652627477084544839331683783755347454889 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1653007102660911541277508473756403516375959511678273908072125662727865637101083473199571663288078742509805929580372256283367981180573453 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanP6) / (13 : Rat)) = N3.frac (1653007102660911541277508473756403516375959511678273908072125662727865637101083473199571663288078742509805929580372256283367981180573453) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((30509837478758204407697416845572936660076222747874746438584305830727791597311526499813425347942212526871582364897948518860133758219733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (1653007102660911541277508473756403516375959511678273908072125662727865637101083473199571663288078742509805929580372256283367981180573453 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (36884130280316893595897314541919984346164242079980974677310373049172645931350704114396673427954983419787082271576272295102808107772596506915914348380599391603 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanH0) - ((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanP6) / (13 : Rat))) = N3.frac (36884130280316893595897314541919984346164242079980974677310373049172645931350704114396673427954983419787082271576272295102808107772596506915914348380599391603) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((30509837478758204407697416845572936660076222747874746438584305830727791597311526499813425347942212526871582364897948518860133758219733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (1653007102660911541277508473756403516375959511678273908072125662727865637101083473199571663288078742509805929580372256283367981180573453 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (36884130280316893597170130010968886232947923604773405384919861873164916840566240874697129968522817694150752452308092926835358673549483144254107693889640950413 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanH0) + ((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanP6) / (13 : Rat))) = N3.frac (36884130280316893597170130010968886232947923604773405384919861873164916840566240874697129968522817694150752452308092926835358673549483144254107693889640950413) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((15348420965 : Int) * 1099511627776 - (30696841929 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G024082P03AtanUp - q11EdgeS005G024082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((36884130280316893597170130010968886232947923604773405384919861873164916840566240874697129968522817694150752452308092926835358673549483144254107693889640950413 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (36884130281518766789041787020050801166418292632486615669845875766245692270022008994142739732269135543830196861204626295317100223364230614890633683732562668173 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanH0) + ((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P03AtanUp - q11EdgeS005G024082P03AtanDown)) = N3.frac (36884130281518766789041787020050801166418292632486615669845875766245692270022008994142739732269135543830196861204626295317100223364230614890633683732562668173) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G024082P03AtanSeries.lo = N3.frac (36884130280316893595897314541919984346164242079980974677310373049172645931350704114396673427954983419787082271576272295102808107772596506915914348380599391603) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cde95d0a10226f9
  have hBridge52 : q11EdgeS005G024082P03AtanSeries.hi = N3.frac (36884130281518766789041787020050801166418292632486615669845875766245692270022008994142739732269135543830196861204626295317100223364230614890633683732562668173) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03fda215b444f539
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (36884130280316893595897314541919984346164242079980974677310373049172645931350704114396673427954983419787082271576272295102808107772596506915914348380599391603 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (36884130280316893595897314541919984346164242079980974677310373049172645931350704114396673427954983419787082271576272295102808107772596506915914348380599391603 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanH0) - ((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanP6) / (13 : Rat))) = q11EdgeS005G024082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (36884130281518766789041787020050801166418292632486615669845875766245692270022008994142739732269135543830196861204626295317100223364230614890633683732562668173 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (36884130281518766789041787020050801166418292632486615669845875766245692270022008994142739732269135543830196861204626295317100223364230614890633683732562668173 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanH0) + ((q11EdgeS005G024082P03AtanDown * q11EdgeS005G024082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G024082P03AtanUp - q11EdgeS005G024082P03AtanDown)) = q11EdgeS005G024082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_78762dcf46f9282a : q11EdgeS005G024082P03AtanShifted.lo = N3.frac (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76b42c0883f8b3aa : q11EdgeS005G024082P03AtanShifted.hi = N3.frac (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanShifted_exact : atanS q11EdgeS005G024082P03AtanReduced = q11EdgeS005G024082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G024082P03AtanReduced q11EdgeS005G024082P03AtanRatio q11EdgeS005G024082P03AtanIndex q11EdgeS005G024082P03AtanSeries q11EdgeS005G024082P03AtanShifted
    q11EdgeS005G024082P03AtanIndex_exact q11EdgeS005G024082P03AtanRatio_exact q11EdgeS005G024082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G024082P03AtanSeries.lo = N3.frac (36884130280316893595897314541919984346164242079980974677310373049172645931350704114396673427954983419787082271576272295102808107772596506915914348380599391603) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cde95d0a10226f9
  have hBridge9 : q11EdgeS005G024082P03AtanSeries.hi = N3.frac (36884130281518766789041787020050801166418292632486615669845875766245692270022008994142739732269135543830196861204626295317100223364230614890633683732562668173) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03fda215b444f539
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (36884130280316893595897314541919984346164242079980974677310373049172645931350704114396673427954983419787082271576272295102808107772596506915914348380599391603 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G024082P03AtanSeries.lo) = N3.frac (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (36884130281518766789041787020050801166418292632486615669845875766245692270022008994142739732269135543830196861204626295317100223364230614890633683732562668173 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G024082P03AtanSeries.hi) = N3.frac (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G024082P03AtanShifted.lo = N3.frac (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78762dcf46f9282a
  have hBridge21 : q11EdgeS005G024082P03AtanShifted.hi = N3.frac (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76b42c0883f8b3aa
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G024082P03AtanSeries.lo) = q11EdgeS005G024082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G024082P03AtanSeries.hi) = q11EdgeS005G024082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G024082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e295621298d8536d : q11EdgeS005G024082P03AtanPositive.lo = N3.frac (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e5e13c3c687867f : q11EdgeS005G024082P03AtanPositive.hi = N3.frac (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G024082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G024082P03AtanPositive_exact : atanP q11EdgeS005G024082P03AtanMagnitude = q11EdgeS005G024082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G024082P03AtanMagnitude q11EdgeS005G024082P03AtanReduced q11EdgeS005G024082P03AtanShifted q11EdgeS005G024082P03AtanPositive
    q11EdgeS005G024082P03AtanReduced_exact q11EdgeS005G024082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P03AtanMagnitude = N3.frac (3832280821036002604689) (7157892762987500000000) := by simp only [q11EdgeS005G024082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (7157892762987500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (3832280821036002604689 : Int) * 1 ≤ (1 : Int) * 7157892762987500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P03AtanShifted.lo = N3.frac (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78762dcf46f9282a
  have hBridge10 : q11EdgeS005G024082P03AtanShifted.hi = N3.frac (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76b42c0883f8b3aa
  have hBridge11 : q11EdgeS005G024082P03AtanPositive.lo = N3.frac (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e295621298d8536d
  have hBridge12 : q11EdgeS005G024082P03AtanPositive.hi = N3.frac (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e5e13c3c687867f
  have hInt13 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt14 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt15 : (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G024082P03AtanShifted.lo = q11EdgeS005G024082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt19 : (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G024082P03AtanShifted.hi = q11EdgeS005G024082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G024082P03AtanValue_exact : atanI q11EdgeS005G024082P03AtanArgument = q11EdgeS005G024082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G024082P03AtanArgument q11EdgeS005G024082P03AtanMagnitude q11EdgeS005G024082P03AtanPositive q11EdgeS005G024082P03AtanValue
    q11EdgeS005G024082P03AtanMagnitude_exact q11EdgeS005G024082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P03AtanArgument = N3.frac (-3832280821036002604689) (7157892762987500000000) := by simp only [q11EdgeS005G024082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (7157892762987500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-3832280821036002604689 : Int) * 1 < (0 : Int) * 7157892762987500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G024082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G024082P03AtanPositive.lo = N3.frac (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e295621298d8536d
  have hBridge10 : q11EdgeS005G024082P03AtanPositive.hi = N3.frac (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e5e13c3c687867f
  have hBridge11 : (-q11EdgeS005G024082P03AtanPositive.hi) = N3.frac (-12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793) (((7343292236328125 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt13 : (-540474807404 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (-12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21449806501479784241407844809834182259657978640780004492221092975027008437874068810139388730694809594117917430407189551350595363328933169324846762323112938068106185782853632 rfl
  have hInt14 : (-12389796865460238529058025341437058548219639439625637694671661791504116537948883037479439852856416554312751123859698440176204455728989645285911408605650864966295692158320793 : Int) * 1099511627776 < ((-540474807404 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3755301179320508157693715855738331212410165113751594386800250559313221794441925262461790980214652415943910037375022995420377512074384357185782900115082261931893814217146367 rfl
  have hBridge15 : (rdn (-q11EdgeS005G024082P03AtanPositive.hi)) = N3.frac (-540474807404) 1099511627776 := root129_rdn_cert (-540474807404 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G024082P03AtanPositive.lo) = N3.frac (-61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739) (((36716461181640625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((-540474807402 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (-61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 107249032779429841406311807123344061189092916623319429015456443264797381222696093283624509266816483445694380626212606010271888649792822987182334399112482957911177975652417535 rfl
  have hInt19 : (-61948984327186573085576196002333573915720917300788481176332640907484091998561349859215047148735074169986310844627349241091038371371227087175285982271388944496250446756756739 : Int) * 1099511627776 ≤ (-540474807402 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18776505624571620589195996204518506171247802149338565379650274406903769938883877079381389287730826604614756712698456723582975727223764645370813913078493042088822024347582464 rfl
  have hBridge20 : (rup (-q11EdgeS005G024082P03AtanPositive.lo)) = N3.frac (-540474807402) 1099511627776 := root129_rup_cert (-540474807402 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G024082P03AtanValue.lo = N3.frac (-135118701851) (274877906944) := by simp only [q11EdgeS005G024082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G024082P03AtanValue.hi = N3.frac (-270237403701) (549755813888) := by simp only [q11EdgeS005G024082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-540474807404 : Int) * 274877906944 = (-135118701851 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G024082P03AtanPositive.hi)) = q11EdgeS005G024082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-540474807402 : Int) * 549755813888 = (-270237403701 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G024082P03AtanPositive.lo)) = q11EdgeS005G024082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G024082P03 : EV := ⟨⟨((44659104807 : Rat) / 549755813888), ((89318209617 : Rat) / 1099511627776)⟩, ⟨((-242565767075 : Rat) / 2199023255552), ((-242565767071 : Rat) / 2199023255552)⟩, ⟨((-135118701851 : Rat) / 274877906944), ((-270237403701 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G024082P03AtU_exact : edge q11EdgeS005G024082P03U q11EdgeS005G024082Y = q11EdgeS005G024082P03 := by
  refine q11Edge082_exact q11EdgeS005G024082P03U q11EdgeS005G024082Y q11EdgeS005G024082P03LogArgument q11EdgeS005G024082P03AtanArgument q11EdgeS005G024082P03LogValue q11EdgeS005G024082P03AtanValue q11EdgeS005G024082P03
    q11EdgeS005G024082P03LogArgument_exact q11EdgeS005G024082P03AtanArgument_exact q11EdgeS005G024082P03LogValue_exact q11EdgeS005G024082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G024082P03U = N3.frac (-3832280821036002604689) (9066087230438599851250) := by simp only [q11EdgeS005G024082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (9066087230438599851250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-3832280821036002604689 : Int) * 1 < (0 : Int) * 9066087230438599851250 := by decide +kernel
  have hBridge19 : q11EdgeS005G024082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (7252869784350879881 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 7252869784350879881 ≤ (5726314210390000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G024082P03LogValue.lo = N3.frac (-242565767075) (1099511627776) := by simp only [q11EdgeS005G024082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G024082P03LogValue.hi = N3.frac (-242565767071) (1099511627776) := by simp only [q11EdgeS005G024082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-242565767075 : Int) * (2199023255552 : Int) = (-242565767075 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.lo) = N3.frac (-242565767075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-242565767071 : Int) * (2199023255552 : Int) = (-242565767071 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.hi) = N3.frac (-242565767071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G024082P03AtanValue.lo = N3.frac (-135118701851) (274877906944) := by simp only [q11EdgeS005G024082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G024082P03AtanValue.hi = N3.frac (-270237403701) (549755813888) := by simp only [q11EdgeS005G024082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-242565767071 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2441589022623 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.hi) - (1 : Rat)) = N3.frac (-2441589022623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9066087230438599851250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-3832280821036002604689 : Int) * (-2441589022623 : Int) * (19936536656597505073740397936640000 : Int) = (9356854784250161577877497746879247 : Int) * 9066087230438599851250 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.hi) - (1 : Rat))) = N3.frac (9356854784250161577877497746879247) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (15575419262966800838859685888 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5726314210390000000 : Int) * (-135118701851 : Int) * (15575419262966800838859685888 : Int) = (-6044782363272116378374140625 : Int) * 7252869784350879881 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G024082Y * q11EdgeS005G024082P03AtanValue.lo) = N3.frac (-6044782363272116378374140625) (15575419262966800838859685888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (15575419262966800838859685888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((9356854784250161577877497746879247 : Int) * 15575419262966800838859685888 + (-6044782363272116378374140625 : Int) * 19936536656597505073740397936640000) * (19936536656597505073740397936640000 : Int) = (1619533359261852613558597746879247 : Int) * 19936536656597505073740397936640000 * 15575419262966800838859685888 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P03AtanValue.lo)) = N3.frac (1619533359261852613558597746879247) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-242565767075 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2441589022627 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.lo) - (1 : Rat)) = N3.frac (-2441589022627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9066087230438599851250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-3832280821036002604689 : Int) * (-2441589022627 : Int) * (19936536656597505073740397936640000 : Int) = (9356854784265490701161641757298003 : Int) * 9066087230438599851250 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.lo) - (1 : Rat))) = N3.frac (9356854784265490701161641757298003) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (7252869784350879881 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (5726314210390000000 : Int) * (-270237403701 : Int) * (31150838525933601677719371776 : Int) = (-12089564726499495926979609375 : Int) * 7252869784350879881 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G024082Y * q11EdgeS005G024082P03AtanValue.hi) = N3.frac (-12089564726499495926979609375) (31150838525933601677719371776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (31150838525933601677719371776 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (19936536656597505073740397936640000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((9356854784265490701161641757298003 : Int) * 31150838525933601677719371776 + (-12089564726499495926979609375 : Int) * 19936536656597505073740397936640000) * (19936536656597505073740397936640000 : Int) = (1619533359305813307894691757298003 : Int) * 19936536656597505073740397936640000 * 31150838525933601677719371776 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P03AtanValue.hi)) = N3.frac (1619533359305813307894691757298003) (19936536656597505073740397936640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (19936536656597505073740397936640000 : Nat) := by decide +kernel
  have hInt79 : (89318209614 : Int) * 19936536656597505073740397936640000 ≤ (1619533359261852613558597746879247 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (1619533359261852613558597746879247 : Int) * 1099511627776 < ((89318209614 : Int)+1) * 19936536656597505073740397936640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P03AtanValue.lo))) = N3.frac (89318209614) 1099511627776 := root129_rdn_cert (89318209614 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (19936536656597505073740397936640000 : Nat) := by decide +kernel
  have hInt83 : ((89318209617 : Int)-1) * 19936536656597505073740397936640000 < (1619533359305813307894691757298003 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (1619533359305813307894691757298003 : Int) * 1099511627776 ≤ (89318209617 : Int) * 19936536656597505073740397936640000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P03AtanValue.hi))) = N3.frac (89318209617) 1099511627776 := root129_rup_cert (89318209617 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G024082P03.g.lo = N3.frac (44659104807) (549755813888) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (89318209614 : Int) * 549755813888 = (44659104807 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P03AtanValue.lo))) = q11EdgeS005G024082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G024082P03.g.hi = N3.frac (89318209617) (1099511627776) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (89318209617 : Int) * 1099511627776 = (89318209617 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G024082Y * q11EdgeS005G024082P03AtanValue.hi))) = q11EdgeS005G024082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G024082P03.l.lo = N3.frac (-242565767075) (2199023255552) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-242565767075 : Int) * 2199023255552 = (-242565767075 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.lo) = q11EdgeS005G024082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G024082P03.l.hi = N3.frac (-242565767071) (2199023255552) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-242565767071 : Int) * 2199023255552 = (-242565767071 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G024082P03LogValue.hi) = q11EdgeS005G024082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G024082P03.a.lo = N3.frac (-135118701851) (274877906944) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-135118701851 : Int) * 274877906944 = (-135118701851 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G024082P03AtanValue.lo = q11EdgeS005G024082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G024082P03.a.hi = N3.frac (-270237403701) (549755813888) := by simp only [q11EdgeS005G024082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-270237403701 : Int) * 549755813888 = (-270237403701 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G024082P03AtanValue.hi = q11EdgeS005G024082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G024082P03_exact : edge (q11EdgeS005G024082X - pinnedEdge 3) q11EdgeS005G024082Y = q11EdgeS005G024082P03 := by
  rw [q11EdgeS005G024082P03U_exact]
  exact q11EdgeS005G024082P03AtU_exact

end Li2Lean.P0.Q11Data
end
