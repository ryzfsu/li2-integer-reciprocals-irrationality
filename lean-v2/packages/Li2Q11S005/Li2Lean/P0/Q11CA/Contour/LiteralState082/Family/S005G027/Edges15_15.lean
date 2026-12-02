/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G027.Coordinates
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

def q11EdgeS005G027082E2U : Rat := ((-26272739400776793694639 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082E2LogArgument : Rat := ((771900912620718687731136281597230907977340321 : Rat) / 187827004613660638359783856482271908025000000)
def q11EdgeS005G027082E2AtanArgument : Rat := ((-26272739400776793694639 : Rat) / 9035711206075000000000)
theorem q11EdgeS005G027082E2U_exact : q11EdgeS005G027082X - 2 = q11EdgeS005G027082E2U := by
  have hBridge1 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1137259111712085195361 : Int) * 1 - (2 : Int) * 13704999256244439445000) * (13704999256244439445000 : Int) = (-26272739400776793694639 : Int) * 13704999256244439445000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082X - (2 : Rat)) = N3.frac (-26272739400776793694639) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082E2U = N3.frac (-26272739400776793694639) (13704999256244439445000) := by simp only [q11EdgeS005G027082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-26272739400776793694639 : Int) * 13704999256244439445000 = (-26272739400776793694639 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G027082X - (2 : Rat)) = q11EdgeS005G027082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G027082E2LogArgument_exact : q11EdgeS005G027082E2U ^ 2 + q11EdgeS005G027082Y ^ 2 = q11EdgeS005G027082E2LogArgument := by
  have hBridge1 : q11EdgeS005G027082E2U = N3.frac (-26272739400776793694639) (13704999256244439445000) := by simp only [q11EdgeS005G027082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-26272739400776793694639 : Int) * (-26272739400776793694639 : Int) * (187827004613660638359783856482271908025000000 : Int) = (690256835621129356614230656597230907977340321 : Int) * 13704999256244439445000 * 13704999256244439445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E2U * q11EdgeS005G027082E2U) = N3.frac (690256835621129356614230656597230907977340321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2U ^ 2) = (q11EdgeS005G027082E2U * q11EdgeS005G027082E2U) := pow_two q11EdgeS005G027082E2U
  have hBridge8 : (q11EdgeS005G027082E2U ^ 2) = N3.frac (690256835621129356614230656597230907977340321) (187827004613660638359783856482271908025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1807142241215000000 : Int) * (1807142241215000000 : Int) * (7513080184546425534391354259290876321 : Int) = (3265763079983573244676225000000000000 : Int) * 2740999851248887889 * 2740999851248887889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G027082Y * q11EdgeS005G027082Y) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G027082Y ^ 2) = (q11EdgeS005G027082Y * q11EdgeS005G027082Y) := pow_two q11EdgeS005G027082Y
  have hBridge16 : (q11EdgeS005G027082Y ^ 2) = N3.frac (3265763079983573244676225000000000000) (7513080184546425534391354259290876321) := hBridge15.trans hBridge14
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7513080184546425534391354259290876321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((690256835621129356614230656597230907977340321 : Int) * 7513080184546425534391354259290876321 + (3265763079983573244676225000000000000 : Int) * 187827004613660638359783856482271908025000000) * (187827004613660638359783856482271908025000000 : Int) = (771900912620718687731136281597230907977340321 : Int) * 187827004613660638359783856482271908025000000 * 7513080184546425534391354259290876321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G027082E2U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = N3.frac (771900912620718687731136281597230907977340321) (187827004613660638359783856482271908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G027082E2LogArgument = N3.frac (771900912620718687731136281597230907977340321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (771900912620718687731136281597230907977340321 : Int) * 187827004613660638359783856482271908025000000 = (771900912620718687731136281597230907977340321 : Int) * 187827004613660638359783856482271908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G027082E2U ^ 2) + (q11EdgeS005G027082Y ^ 2)) = q11EdgeS005G027082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G027082E2AtanArgument_exact : q11EdgeS005G027082E2U / q11EdgeS005G027082Y = q11EdgeS005G027082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G027082E2U = N3.frac (-26272739400776793694639) (13704999256244439445000) := by simp only [q11EdgeS005G027082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1807142241215000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-26272739400776793694639 : Int) * 2740999851248887889 * (9035711206075000000000 : Int) = (-26272739400776793694639 : Int) * 13704999256244439445000 * (1807142241215000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E2U / q11EdgeS005G027082Y) = N3.frac (-26272739400776793694639) (9035711206075000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G027082E2AtanArgument = N3.frac (-26272739400776793694639) (9035711206075000000000) := by simp only [q11EdgeS005G027082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-26272739400776793694639 : Int) * 9035711206075000000000 = (-26272739400776793694639 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082E2U / q11EdgeS005G027082Y) = q11EdgeS005G027082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G027082E2LogK : Int := 2
def q11EdgeS005G027082E2LogDown : Rat := ((70603035645 : Rat) / 68719476736)
def q11EdgeS005G027082E2LogUp : Rat := ((1129648570321 : Rat) / 1099511627776)
def q11EdgeS005G027082E2LogY : Rat := ((1883558909 : Rat) / 139322512381)
theorem q11EdgeS005G027082E2LogK_exact : logRed q11EdgeS005G027082E2LogArgument = q11EdgeS005G027082E2LogK := by
  have hBridge1 : q11EdgeS005G027082E2LogArgument = N3.frac (771900912620718687731136281597230907977340321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (187827004613660638359783856482271908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (14436045105731219847877454459280781131154081 : Int) * 771900912620718687731136281597230907977340321 + (-59326913159628509008496943117462437081190385 : Int) * 187827004613660638359783856482271908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G027082E2LogArgument.num = (771900912620718687731136281597230907977340321 : Int) ∧ q11EdgeS005G027082E2LogArgument.den = (187827004613660638359783856482271908025000000 : Nat) := N3.canonical hInt2 (14436045105731219847877454459280781131154081) (-59326913159628509008496943117462437081190385) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 771900912620718687731136281597230907977340321 := by decide +kernel
  have hInt6 : (771900912620718687731136281597230907977340321 : Nat) < 2 ^ (149 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 771900912620718687731136281597230907977340321 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 147 ≤ 187827004613660638359783856482271908025000000 := by decide +kernel
  have hInt9 : (187827004613660638359783856482271908025000000 : Nat) < 2 ^ (147 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 187827004613660638359783856482271908025000000 = 147 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751308018454642553439135425929087632100000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (771900912620718687731136281597230907977340321 : Int) * 1 * (751308018454642553439135425929087632100000000 : Int) = (771900912620718687731136281597230907977340321 : Int) * 187827004613660638359783856482271908025000000 * (4 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082E2LogArgument / pow2z (2 : Int)) = N3.frac (771900912620718687731136281597230907977340321) (751308018454642553439135425929087632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (751308018454642553439135425929087632100000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (771900912620718687731136281597230907977340321 : Int) * 3 ≤ (4 : Int) * 751308018454642553439135425929087632100000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G027082E2LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (751308018454642553439135425929087632100000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 751308018454642553439135425929087632100000000 ≤ (771900912620718687731136281597230907977340321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G027082E2LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 147 = 2 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G027082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G027082E2LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 771900912620718687731136281597230907977340321 : Int) - (Nat.log2 187827004613660638359783856482271908025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G027082E2LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS005G027082E2LogDown_exact : rdn (q11EdgeS005G027082E2LogArgument / pow2z q11EdgeS005G027082E2LogK) = q11EdgeS005G027082E2LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G027082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G027082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E2LogArgument = N3.frac (771900912620718687731136281597230907977340321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (751308018454642553439135425929087632100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (771900912620718687731136281597230907977340321 : Int) * 1 * (751308018454642553439135425929087632100000000 : Int) = (771900912620718687731136281597230907977340321 : Int) * 187827004613660638359783856482271908025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E2LogArgument / pow2z q11EdgeS005G027082E2LogK) = N3.frac (771900912620718687731136281597230907977340321) (751308018454642553439135425929087632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (751308018454642553439135425929087632100000000 : Nat) := by decide +kernel
  have hInt17 : (1129648570320 : Int) * 751308018454642553439135425929087632100000000 ≤ (771900912620718687731136281597230907977340321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (771900912620718687731136281597230907977340321 : Int) * 1099511627776 < ((1129648570320 : Int)+1) * 751308018454642553439135425929087632100000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G027082E2LogArgument / pow2z q11EdgeS005G027082E2LogK)) = N3.frac (1129648570320) 1099511627776 := root129_rdn_cert (1129648570320 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082E2LogDown = N3.frac (70603035645) (68719476736) := by simp only [q11EdgeS005G027082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1129648570320 : Int) * 68719476736 = (70603035645 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G027082E2LogArgument / pow2z q11EdgeS005G027082E2LogK)) = q11EdgeS005G027082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082E2LogUp_exact : rup (q11EdgeS005G027082E2LogArgument / pow2z q11EdgeS005G027082E2LogK) = q11EdgeS005G027082E2LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 2) = 4 := by decide +kernel
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G027082E2LogK = pow2z (2 : Int) := by simp only [q11EdgeS005G027082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G027082E2LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E2LogArgument = N3.frac (771900912620718687731136281597230907977340321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (187827004613660638359783856482271908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (751308018454642553439135425929087632100000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (771900912620718687731136281597230907977340321 : Int) * 1 * (751308018454642553439135425929087632100000000 : Int) = (771900912620718687731136281597230907977340321 : Int) * 187827004613660638359783856482271908025000000 * (4 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E2LogArgument / pow2z q11EdgeS005G027082E2LogK) = N3.frac (771900912620718687731136281597230907977340321) (751308018454642553439135425929087632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (751308018454642553439135425929087632100000000 : Nat) := by decide +kernel
  have hInt17 : ((1129648570321 : Int)-1) * 751308018454642553439135425929087632100000000 < (771900912620718687731136281597230907977340321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (771900912620718687731136281597230907977340321 : Int) * 1099511627776 ≤ (1129648570321 : Int) * 751308018454642553439135425929087632100000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G027082E2LogArgument / pow2z q11EdgeS005G027082E2LogK)) = N3.frac (1129648570321) 1099511627776 := root129_rup_cert (1129648570321 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G027082E2LogUp = N3.frac (1129648570321) (1099511627776) := by simp only [q11EdgeS005G027082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1129648570321 : Int) * 1099511627776 = (1129648570321 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G027082E2LogArgument / pow2z q11EdgeS005G027082E2LogK)) = q11EdgeS005G027082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G027082E2LogY_exact : logCoordinate q11EdgeS005G027082E2LogDown = q11EdgeS005G027082E2LogY := by
  have hBridge1 : q11EdgeS005G027082E2LogDown = N3.frac (70603035645) (68719476736) := by simp only [q11EdgeS005G027082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((70603035645 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (1883558909 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G027082E2LogDown - (1 : Rat)) = N3.frac (1883558909) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((70603035645 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (139322512381 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G027082E2LogDown + (1 : Rat)) = N3.frac (139322512381) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1883558909 : Int) * 68719476736 * (139322512381 : Int) = (1883558909 : Int) * 68719476736 * (139322512381 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G027082E2LogDown - (1 : Rat)) / (q11EdgeS005G027082E2LogDown + (1 : Rat))) = N3.frac (1883558909) (139322512381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G027082E2LogDown = ((q11EdgeS005G027082E2LogDown - (1 : Rat)) / (q11EdgeS005G027082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G027082E2LogDown = N3.frac (1883558909) (139322512381) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1883558909 : Int) * 139322512381 = (1883558909 : Int) * 139322512381 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G027082E2LogDown = q11EdgeS005G027082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G027082E2LogH0 : Rat := ((9548665385248645697172035012646435465296404664234185010631389989842202300850743060275274601237589587445435068362828 : Rat) / 9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465)
def q11EdgeS005G027082E2LogH1 : Rat := ((163983440497504578492522682576941787100699884784771030593771068769302906956078710488807113923 : Rat) / 491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065)
def q11EdgeS005G027082E2LogH2 : Rat := ((5068946669975359799173970043962898722556784219127567020159869220421728 : Rat) / 25341424473428144902450304508634832424422399726496710145648631067173665)
def q11EdgeS005G027082E2LogH3 : Rat := ((37306295641776362162649118855896543314861669279 : Rat) / 261106945496558966714402926653231407159668157253)
def q11EdgeS005G027082E2LogH4 : Rat := ((213550317165165940613300 : Rat) / 1921665483159235930626939)
def q11EdgeS005G027082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082E2LogP1 : Rat := ((3547794163673270281 : Rat) / 19410762456153898289161)
def q11EdgeS005G027082E2LogP2 : Rat := ((12586843427794119315559632477277818961 : Rat) / 376777699129233718202601625762238682770083921)
def q11EdgeS005G027082E2LogP3 : Rat := ((44655529652197236085001969103045837669440087929939598041 : Rat) / 7313542416573779192626350507542520180208484769551720099754294680281)
def q11EdgeS005G027082E2LogP4 : Rat := ((158428627475804015304241623233664984028646056519630771985681176169091119521 : Rat) / 141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241)
def q11EdgeS005G027082E2LogP5 : Rat := ((562072159917424195767429990134856873600744456570141190288497288262722668307513637477508255401 : Rat) / 2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801)
def q11EdgeS005G027082E2LogP6 : Rat := ((1994116328518266604788538549592129399107072290658108617075574220735026933445563264802071333411795138656651037681 : Rat) / 53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961)
theorem q11EdgeS005G027082E2LogH6_exact : hsum (q11EdgeS005G027082E2LogY ^ 2) 6 0 = q11EdgeS005G027082E2LogH6 := by
  have hBridge1 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge8 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G027082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G027082E2LogH5_exact : hsum (q11EdgeS005G027082E2LogY ^ 2) 5 1 = q11EdgeS005G027082E2LogH5 := by
  have hBridge1 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge8 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3547794163673270281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19410762456153898289161 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH6)) = q11EdgeS005G027082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 5 0 q11EdgeS005G027082E2LogH6 q11EdgeS005G027082E2LogH5 q11EdgeS005G027082E2LogH6_exact hBridge32
theorem q11EdgeS005G027082E2LogH4_exact : hsum (q11EdgeS005G027082E2LogY ^ 2) 4 2 = q11EdgeS005G027082E2LogH4 := by
  have hBridge1 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge8 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E2LogH4 = N3.frac (213550317165165940613300) (1921665483159235930626939) := by simp only [q11EdgeS005G027082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (213518387017692881180771 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3547794163673270281 : Int) * (1 : Int) * (213518387017692881180771 : Int) = (3547794163673270281 : Int) * 19410762456153898289161 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH5) = N3.frac (3547794163673270281) (213518387017692881180771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (213518387017692881180771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1921665483159235930626939 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 213518387017692881180771 + (3547794163673270281 : Int) * 9) * (1921665483159235930626939 : Int) = (213550317165165940613300 : Int) * 9 * 213518387017692881180771 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH5)) = N3.frac (213550317165165940613300) (1921665483159235930626939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1921665483159235930626939 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1921665483159235930626939 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (213550317165165940613300 : Int) * 1921665483159235930626939 = (213550317165165940613300 : Int) * 1921665483159235930626939 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH5)) = q11EdgeS005G027082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 4 1 q11EdgeS005G027082E2LogH5 q11EdgeS005G027082E2LogH4 q11EdgeS005G027082E2LogH5_exact hBridge32
theorem q11EdgeS005G027082E2LogH3_exact : hsum (q11EdgeS005G027082E2LogY ^ 2) 3 3 = q11EdgeS005G027082E2LogH3 := by
  have hBridge1 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge8 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E2LogH3 = N3.frac (37306295641776362162649118855896543314861669279) (261106945496558966714402926653231407159668157253) := by simp only [q11EdgeS005G027082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E2LogH4 = N3.frac (213550317165165940613300) (1921665483159235930626939) := by simp only [q11EdgeS005G027082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1921665483159235930626939 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (37300992213794138102057560950461629594238308179 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3547794163673270281 : Int) * (213550317165165940613300 : Int) * (37300992213794138102057560950461629594238308179 : Int) = (757632568889151513079700776416245803337300 : Int) * 19410762456153898289161 * 1921665483159235930626939 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH4) = N3.frac (757632568889151513079700776416245803337300) (37300992213794138102057560950461629594238308179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (37300992213794138102057560950461629594238308179 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (261106945496558966714402926653231407159668157253 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 37300992213794138102057560950461629594238308179 + (757632568889151513079700776416245803337300 : Int) * 7) * (261106945496558966714402926653231407159668157253 : Int) = (37306295641776362162649118855896543314861669279 : Int) * 7 * 37300992213794138102057560950461629594238308179 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH4)) = N3.frac (37306295641776362162649118855896543314861669279) (261106945496558966714402926653231407159668157253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261106945496558966714402926653231407159668157253 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (261106945496558966714402926653231407159668157253 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (37306295641776362162649118855896543314861669279 : Int) * 261106945496558966714402926653231407159668157253 = (37306295641776362162649118855896543314861669279 : Int) * 261106945496558966714402926653231407159668157253 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH4)) = q11EdgeS005G027082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 3 2 q11EdgeS005G027082E2LogH4 q11EdgeS005G027082E2LogH3 q11EdgeS005G027082E2LogH4_exact hBridge32
theorem q11EdgeS005G027082E2LogH2_exact : hsum (q11EdgeS005G027082E2LogY ^ 2) 2 4 = q11EdgeS005G027082E2LogH2 := by
  have hBridge1 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge8 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E2LogH2 = N3.frac (5068946669975359799173970043962898722556784219127567020159869220421728) (25341424473428144902450304508634832424422399726496710145648631067173665) := by simp only [q11EdgeS005G027082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E2LogH3 = N3.frac (37306295641776362162649118855896543314861669279) (261106945496558966714402926653231407159668157253) := by simp only [q11EdgeS005G027082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (261106945496558966714402926653231407159668157253 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5068284894685628980490060901726966484884479945299342029129726213434733 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3547794163673270281 : Int) * (37306295641776362162649118855896543314861669279 : Int) * (5068284894685628980490060901726966484884479945299342029129726213434733 : Int) = (132355057946163736781828447186447534460854765644998206028601397399 : Int) * 19410762456153898289161 * 261106945496558966714402926653231407159668157253 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH3) = N3.frac (132355057946163736781828447186447534460854765644998206028601397399) (5068284894685628980490060901726966484884479945299342029129726213434733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5068284894685628980490060901726966484884479945299342029129726213434733 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (25341424473428144902450304508634832424422399726496710145648631067173665 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5068284894685628980490060901726966484884479945299342029129726213434733 + (132355057946163736781828447186447534460854765644998206028601397399 : Int) * 5) * (25341424473428144902450304508634832424422399726496710145648631067173665 : Int) = (5068946669975359799173970043962898722556784219127567020159869220421728 : Int) * 5 * 5068284894685628980490060901726966484884479945299342029129726213434733 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH3)) = N3.frac (5068946669975359799173970043962898722556784219127567020159869220421728) (25341424473428144902450304508634832424422399726496710145648631067173665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25341424473428144902450304508634832424422399726496710145648631067173665 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (25341424473428144902450304508634832424422399726496710145648631067173665 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5068946669975359799173970043962898722556784219127567020159869220421728 : Int) * 25341424473428144902450304508634832424422399726496710145648631067173665 = (5068946669975359799173970043962898722556784219127567020159869220421728 : Int) * 25341424473428144902450304508634832424422399726496710145648631067173665 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH3)) = q11EdgeS005G027082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 2 3 q11EdgeS005G027082E2LogH3 q11EdgeS005G027082E2LogH2 q11EdgeS005G027082E2LogH3_exact hBridge32
theorem q11EdgeS005G027082E2LogH1_exact : hsum (q11EdgeS005G027082E2LogY ^ 2) 1 5 = q11EdgeS005G027082E2LogH1 := by
  have hBridge1 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge8 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E2LogH1 = N3.frac (163983440497504578492522682576941787100699884784771030593771068769302906956078710488807113923) (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065) := by simp only [q11EdgeS005G027082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E2LogH2 = N3.frac (5068946669975359799173970043962898722556784219127567020159869220421728) (25341424473428144902450304508634832424422399726496710145648631067173665) := by simp only [q11EdgeS005G027082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (25341424473428144902450304508634832424422399726496710145648631067173665 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3547794163673270281 : Int) * (5068946669975359799173970043962898722556784219127567020159869220421728 : Int) * (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 : Int) = (17983579411709639998202587898574387855831598665181642376182869969564934811730251749065568 : Int) * 19410762456153898289161 * 25341424473428144902450304508634832424422399726496710145648631067173665 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH2) = N3.frac (17983579411709639998202587898574387855831598665181642376182869969564934811730251749065568) (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 + (17983579411709639998202587898574387855831598665181642376182869969564934811730251749065568 : Int) * 3) * (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 : Int) = (163983440497504578492522682576941787100699884784771030593771068769302906956078710488807113923 : Int) * 3 * 491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH2)) = N3.frac (163983440497504578492522682576941787100699884784771030593771068769302906956078710488807113923) (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (163983440497504578492522682576941787100699884784771030593771068769302906956078710488807113923 : Int) * 491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 = (163983440497504578492522682576941787100699884784771030593771068769302906956078710488807113923 : Int) * 491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH2)) = q11EdgeS005G027082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 1 4 q11EdgeS005G027082E2LogH2 q11EdgeS005G027082E2LogH1 q11EdgeS005G027082E2LogH2_exact hBridge32
theorem q11EdgeS005G027082E2LogH0_exact : hsum (q11EdgeS005G027082E2LogY ^ 2) 0 6 = q11EdgeS005G027082E2LogH0 := by
  have hBridge1 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge6 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge8 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G027082E2LogH0 = N3.frac (9548665385248645697172035012646435465296404664234185010631389989842202300850743060275274601237589587445435068362828) (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465) := by simp only [q11EdgeS005G027082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G027082E2LogH1 = N3.frac (163983440497504578492522682576941787100699884784771030593771068769302906956078710488807113923) (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065) := by simp only [q11EdgeS005G027082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3547794163673270281 : Int) * (163983440497504578492522682576941787100699884784771030593771068769302906956078710488807113923 : Int) * (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 : Int) = (581779493136109736704648999752023173564103145576113560357785838226532291197687038781192723677812244394737222363 : Int) * 19410762456153898289161 * 491896370754278606557573439967129638138532159558317546854184657698000026063800940711174145065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH1) = N3.frac (581779493136109736704648999752023173564103145576113560357785838226532291197687038781192723677812244394737222363) (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 + (581779493136109736704648999752023173564103145576113560357785838226532291197687038781192723677812244394737222363 : Int) * 1) * (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 : Int) = (9548665385248645697172035012646435465296404664234185010631389989842202300850743060275274601237589587445435068362828 : Int) * 1 * 9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH1)) = N3.frac (9548665385248645697172035012646435465296404664234185010631389989842202300850743060275274601237589587445435068362828) (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (9548665385248645697172035012646435465296404664234185010631389989842202300850743060275274601237589587445435068362828 : Int) * 9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 = (9548665385248645697172035012646435465296404664234185010631389989842202300850743060275274601237589587445435068362828 : Int) * 9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G027082E2LogY ^ 2) * q11EdgeS005G027082E2LogH1)) = q11EdgeS005G027082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 0 5 q11EdgeS005G027082E2LogH1 q11EdgeS005G027082E2LogH0 q11EdgeS005G027082E2LogH1_exact hBridge32
theorem q11EdgeS005G027082E2LogP0_exact : (q11EdgeS005G027082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G027082E2LogP0 := by
  have hBridge1 : q11EdgeS005G027082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G027082E2LogP1_exact : (q11EdgeS005G027082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G027082E2LogP1 := by
  have hBridge1 : q11EdgeS005G027082E2LogP1 = N3.frac (3547794163673270281) (19410762456153898289161) := by simp only [q11EdgeS005G027082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge10 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3547794163673270281 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 1 * 19410762456153898289161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E2LogP0 * (q11EdgeS005G027082E2LogY ^ 2)) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3547794163673270281 : Int) * 19410762456153898289161 = (3547794163673270281 : Int) * 19410762456153898289161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E2LogP0 * (q11EdgeS005G027082E2LogY ^ 2)) = q11EdgeS005G027082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 0 q11EdgeS005G027082E2LogP0 q11EdgeS005G027082E2LogP1 q11EdgeS005G027082E2LogP0_exact hBridge19
theorem q11EdgeS005G027082E2LogP2_exact : (q11EdgeS005G027082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G027082E2LogP2 := by
  have hBridge1 : q11EdgeS005G027082E2LogP2 = N3.frac (12586843427794119315559632477277818961) (376777699129233718202601625762238682770083921) := by simp only [q11EdgeS005G027082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E2LogP1 = N3.frac (3547794163673270281) (19410762456153898289161) := by simp only [q11EdgeS005G027082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge10 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge9.trans hBridge8
  have hInt11 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (376777699129233718202601625762238682770083921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3547794163673270281 : Int) * (3547794163673270281 : Int) * (376777699129233718202601625762238682770083921 : Int) = (12586843427794119315559632477277818961 : Int) * 19410762456153898289161 * 19410762456153898289161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E2LogP1 * (q11EdgeS005G027082E2LogY ^ 2)) = N3.frac (12586843427794119315559632477277818961) (376777699129233718202601625762238682770083921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (376777699129233718202601625762238682770083921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (376777699129233718202601625762238682770083921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12586843427794119315559632477277818961 : Int) * 376777699129233718202601625762238682770083921 = (12586843427794119315559632477277818961 : Int) * 376777699129233718202601625762238682770083921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E2LogP1 * (q11EdgeS005G027082E2LogY ^ 2)) = q11EdgeS005G027082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 1 q11EdgeS005G027082E2LogP1 q11EdgeS005G027082E2LogP2 q11EdgeS005G027082E2LogP1_exact hBridge19
theorem q11EdgeS005G027082E2LogP3_exact : (q11EdgeS005G027082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G027082E2LogP3 := by
  have hBridge1 : q11EdgeS005G027082E2LogP3 = N3.frac (44655529652197236085001969103045837669440087929939598041) (7313542416573779192626350507542520180208484769551720099754294680281) := by simp only [q11EdgeS005G027082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E2LogP2 = N3.frac (12586843427794119315559632477277818961) (376777699129233718202601625762238682770083921) := by simp only [q11EdgeS005G027082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge10 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge9.trans hBridge8
  have hInt11 : (376777699129233718202601625762238682770083921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (7313542416573779192626350507542520180208484769551720099754294680281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12586843427794119315559632477277818961 : Int) * (3547794163673270281 : Int) * (7313542416573779192626350507542520180208484769551720099754294680281 : Int) = (44655529652197236085001969103045837669440087929939598041 : Int) * 376777699129233718202601625762238682770083921 * 19410762456153898289161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E2LogP2 * (q11EdgeS005G027082E2LogY ^ 2)) = N3.frac (44655529652197236085001969103045837669440087929939598041) (7313542416573779192626350507542520180208484769551720099754294680281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7313542416573779192626350507542520180208484769551720099754294680281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (7313542416573779192626350507542520180208484769551720099754294680281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (44655529652197236085001969103045837669440087929939598041 : Int) * 7313542416573779192626350507542520180208484769551720099754294680281 = (44655529652197236085001969103045837669440087929939598041 : Int) * 7313542416573779192626350507542520180208484769551720099754294680281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E2LogP2 * (q11EdgeS005G027082E2LogY ^ 2)) = q11EdgeS005G027082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 2 q11EdgeS005G027082E2LogP2 q11EdgeS005G027082E2LogP3 q11EdgeS005G027082E2LogP2_exact hBridge19
theorem q11EdgeS005G027082E2LogP4_exact : (q11EdgeS005G027082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G027082E2LogP4 := by
  have hBridge1 : q11EdgeS005G027082E2LogP4 = N3.frac (158428627475804015304241623233664984028646056519630771985681176169091119521) (141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241) := by simp only [q11EdgeS005G027082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E2LogP3 = N3.frac (44655529652197236085001969103045837669440087929939598041) (7313542416573779192626350507542520180208484769551720099754294680281) := by simp only [q11EdgeS005G027082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge10 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge9.trans hBridge8
  have hInt11 : (7313542416573779192626350507542520180208484769551720099754294680281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (44655529652197236085001969103045837669440087929939598041 : Int) * (3547794163673270281 : Int) * (141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241 : Int) = (158428627475804015304241623233664984028646056519630771985681176169091119521 : Int) * 7313542416573779192626350507542520180208484769551720099754294680281 * 19410762456153898289161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E2LogP3 * (q11EdgeS005G027082E2LogY ^ 2)) = N3.frac (158428627475804015304241623233664984028646056519630771985681176169091119521) (141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (158428627475804015304241623233664984028646056519630771985681176169091119521 : Int) * 141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241 = (158428627475804015304241623233664984028646056519630771985681176169091119521 : Int) * 141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E2LogP3 * (q11EdgeS005G027082E2LogY ^ 2)) = q11EdgeS005G027082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 3 q11EdgeS005G027082E2LogP3 q11EdgeS005G027082E2LogP4 q11EdgeS005G027082E2LogP3_exact hBridge19
theorem q11EdgeS005G027082E2LogP5_exact : (q11EdgeS005G027082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G027082E2LogP5 := by
  have hBridge1 : q11EdgeS005G027082E2LogP5 = N3.frac (562072159917424195767429990134856873600744456570141190288497288262722668307513637477508255401) (2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801) := by simp only [q11EdgeS005G027082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E2LogP4 = N3.frac (158428627475804015304241623233664984028646056519630771985681176169091119521) (141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241) := by simp only [q11EdgeS005G027082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge10 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge9.trans hBridge8
  have hInt11 : (141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (158428627475804015304241623233664984028646056519630771985681176169091119521 : Int) * (3547794163673270281 : Int) * (2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801 : Int) = (562072159917424195767429990134856873600744456570141190288497288262722668307513637477508255401 : Int) * 141961434561119366971882666657180270747051128299658743680861373073015880537893489382734241 * 19410762456153898289161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E2LogP4 * (q11EdgeS005G027082E2LogY ^ 2)) = N3.frac (562072159917424195767429990134856873600744456570141190288497288262722668307513637477508255401) (2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (562072159917424195767429990134856873600744456570141190288497288262722668307513637477508255401 : Int) * 2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801 = (562072159917424195767429990134856873600744456570141190288497288262722668307513637477508255401 : Int) * 2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E2LogP4 * (q11EdgeS005G027082E2LogY ^ 2)) = q11EdgeS005G027082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 4 q11EdgeS005G027082E2LogP4 q11EdgeS005G027082E2LogP5 q11EdgeS005G027082E2LogP4_exact hBridge19
theorem q11EdgeS005G027082E2LogP6_exact : (q11EdgeS005G027082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G027082E2LogP6 := by
  have hBridge1 : q11EdgeS005G027082E2LogP6 = N3.frac (1994116328518266604788538549592129399107072290658108617075574220735026933445563264802071333411795138656651037681) (53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961) := by simp only [q11EdgeS005G027082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G027082E2LogP5 = N3.frac (562072159917424195767429990134856873600744456570141190288497288262722668307513637477508255401) (2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801) := by simp only [q11EdgeS005G027082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge8 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge10 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge9.trans hBridge8
  have hInt11 : (2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (562072159917424195767429990134856873600744456570141190288497288262722668307513637477508255401 : Int) * (3547794163673270281 : Int) * (53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961 : Int) = (1994116328518266604788538549592129399107072290658108617075574220735026933445563264802071333411795138656651037681 : Int) * 2755579684200724267658104001052433893830545616475789003483703377778925185731470526186578184275299213622233861801 * 19410762456153898289161 := by decide +kernel
  have hBridge15 : (q11EdgeS005G027082E2LogP5 * (q11EdgeS005G027082E2LogY ^ 2)) = N3.frac (1994116328518266604788538549592129399107072290658108617075574220735026933445563264802071333411795138656651037681) (53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1994116328518266604788538549592129399107072290658108617075574220735026933445563264802071333411795138656651037681 : Int) * 53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961 = (1994116328518266604788538549592129399107072290658108617075574220735026933445563264802071333411795138656651037681 : Int) * 53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G027082E2LogP5 * (q11EdgeS005G027082E2LogY ^ 2)) = q11EdgeS005G027082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2LogY ^ 2) 5 q11EdgeS005G027082E2LogP5 q11EdgeS005G027082E2LogP6 q11EdgeS005G027082E2LogP5_exact hBridge19
def q11EdgeS005G027082E2LogPositive : QI := ⟨((1553978089737 : Rat) / 1099511627776), ((1553978089739 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082E2LogPositive_exact : logPos q11EdgeS005G027082E2LogArgument q11EdgeS005G027082E2LogK = q11EdgeS005G027082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G027082E2LogArgument q11EdgeS005G027082E2LogK q11EdgeS005G027082E2LogDown q11EdgeS005G027082E2LogUp q11EdgeS005G027082E2LogY q11EdgeS005G027082E2LogH0 q11EdgeS005G027082E2LogP6 q11EdgeS005G027082E2LogPositive
    q11EdgeS005G027082E2LogDown_exact q11EdgeS005G027082E2LogUp_exact q11EdgeS005G027082E2LogY_exact q11EdgeS005G027082E2LogH0_exact q11EdgeS005G027082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E2LogDown = N3.frac (70603035645) (68719476736) := by simp only [q11EdgeS005G027082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082E2LogUp = N3.frac (1129648570321) (1099511627776) := by simp only [q11EdgeS005G027082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082E2LogY = N3.frac (1883558909) (139322512381) := by simp only [q11EdgeS005G027082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G027082E2LogH0 = N3.frac (9548665385248645697172035012646435465296404664234185010631389989842202300850743060275274601237589587445435068362828) (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465) := by simp only [q11EdgeS005G027082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082E2LogP6 = N3.frac (1994116328518266604788538549592129399107072290658108617075574220735026933445563264802071333411795138656651037681) (53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961) := by simp only [q11EdgeS005G027082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (70603035645 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G027082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (139322512381 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 139322512381 ≤ (1883558909 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G027082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1883558909 : Int) * (9548665385248645697172035012646435465296404664234185010631389989842202300850743060275274601237589587445435068362828 : Int) * (1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165 : Int) = (17985473755445003783092902653730121187752603330987452839129014330420699647947715370451417467582484293118483774395828723834652 : Int) * 139322512381 * 9548083605755509587435330363646683442122840561088608897071032204003975768559545373236493408513911775201040331140465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0) = N3.frac (17985473755445003783092902653730121187752603330987452839129014330420699647947715370451417467582484293118483774395828723834652) (1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (17985473755445003783092902653730121187752603330987452839129014330420699647947715370451417467582484293118483774395828723834652 : Int) * (1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165 : Int) = (35970947510890007566185805307460242375505206661974905678258028660841399295895430740902834935164968586236967548791657447669304 : Int) * 1 * 1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0)) = N3.frac (35970947510890007566185805307460242375505206661974905678258028660841399295895430740902834935164968586236967548791657447669304) (1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (7452068983232021178911063952054361319430446873731442737627838541713701548535788880502165343539167631163325467995353738910111322073970066691076141 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1883558909 : Int) * (1994116328518266604788538549592129399107072290658108617075574220735026933445563264802071333411795138656651037681 : Int) * (7452068983232021178911063952054361319430446873731442737627838541713701548535788880502165343539167631163325467995353738910111322073970066691076141 : Int) = (3756035576162951832686633846174193645968942657976117958782367349756192508846340753941067581701296099099625354128142250029 : Int) * 139322512381 * 53487902679023833981711320314281645163626823397999190705017914715045304682013828437538484152776438375985515153106573800338216010238961 := by decide +kernel
  have hBridge31 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) = N3.frac (3756035576162951832686633846174193645968942657976117958782367349756192508846340753941067581701296099099625354128142250029) (7452068983232021178911063952054361319430446873731442737627838541713701548535788880502165343539167631163325467995353738910111322073970066691076141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (139322512381 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1883558909 : Int) * (1883558909 : Int) * (19410762456153898289161 : Int) = (3547794163673270281 : Int) * 139322512381 * 139322512381 := by decide +kernel
  have hBridge36 : (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) = N3.frac (3547794163673270281) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G027082E2LogY ^ 2) = (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogY) := pow_two q11EdgeS005G027082E2LogY
  have hBridge38 : (q11EdgeS005G027082E2LogY ^ 2) = N3.frac (3547794163673270281) (19410762456153898289161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 19410762456153898289161 - (3547794163673270281 : Int) * 1) * (19410762456153898289161 : Int) = (19407214661990225018880 : Int) * 1 * 19410762456153898289161 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2)) = N3.frac (19407214661990225018880) (19410762456153898289161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (7452068983232021178911063952054361319430446873731442737627838541713701548535788880502165343539167631163325467995353738910111322073970066691076141 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (19410762456153898289161 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (7450706934373522101454601962698609695233511198207004746571379409609556884476742049561232194691064850305046477571867668303398190387148652575457280 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (19407214661990225018880 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3756035576162951832686633846174193645968942657976117958782367349756192508846340753941067581701296099099625354128142250029 : Int) * 19410762456153898289161 * (7450706934373522101454601962698609695233511198207004746571379409609556884476742049561232194691064850305046477571867668303398190387148652575457280 : Int) = (3756035576162951832686633846174193645968942657976117958782367349756192508846340753941067581701296099099625354128142250029 : Int) * 7452068983232021178911063952054361319430446873731442737627838541713701548535788880502165343539167631163325467995353738910111322073970066691076141 * (19407214661990225018880 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2))) = N3.frac (3756035576162951832686633846174193645968942657976117958782367349756192508846340753941067581701296099099625354128142250029) (7450706934373522101454601962698609695233511198207004746571379409609556884476742049561232194691064850305046477571867668303398190387148652575457280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (7450706934373522101454601962698609695233511198207004746571379409609556884476742049561232194691064850305046477571867668303398190387148652575457280 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (3725353467186761050727300981349304847616755599103502373285689704804778442238371024780616097345532425152523238785933834151699095193574326287728640 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3756035576162951832686633846174193645968942657976117958782367349756192508846340753941067581701296099099625354128142250029 : Int) * (3725353467186761050727300981349304847616755599103502373285689704804778442238371024780616097345532425152523238785933834151699095193574326287728640 : Int) = (3756035576162951832686633846174193645968942657976117958782367349756192508846340753941067581701296099099625354128142250029 : Int) * 1 * 7450706934373522101454601962698609695233511198207004746571379409609556884476742049561232194691064850305046477571867668303398190387148652575457280 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2)))) = N3.frac (3756035576162951832686633846174193645968942657976117958782367349756192508846340753941067581701296099099625354128142250029) (3725353467186761050727300981349304847616755599103502373285689704804778442238371024780616097345532425152523238785933834151699095193574326287728640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS005G027082E2LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS005G027082E2LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G027082E2LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G027082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1129648570321 : Int) * 68719476736 - (70603035645 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge70 : (q11EdgeS005G027082E2LogUp - q11EdgeS005G027082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1129648570320 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (70603035645 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 68719476736 * (1129648570320 : Int) = (1 : Int) * 1099511627776 * (70603035645 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G027082E2LogUp - q11EdgeS005G027082E2LogDown) / q11EdgeS005G027082E2LogDown) = N3.frac (1) (1129648570320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (3725353467186761050727300981349304847616755599103502373285689704804778442238371024780616097345532425152523238785933834151699095193574326287728640 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((35970947510890007566185805307460242375505206661974905678258028660841399295895430740902834935164968586236967548791657447669304 : Int) * 3725353467186761050727300981349304847616755599103502373285689704804778442238371024780616097345532425152523238785933834151699095193574326287728640 - (3756035576162951832686633846174193645968942657976117958782367349756192508846340753941067581701296099099625354128142250029 : Int) * 1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165) * (172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168 : Int) = (4653972666260168961166390706895472674389902789004628618984048004989059347665305163509929678186843331806113082859804035800579751880444434264025057 : Int) * 1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165 * 3725353467186761050727300981349304847616755599103502373285689704804778442238371024780616097345532425152523238785933834151699095193574326287728640 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2))))) = N3.frac (4653972666260168961166390706895472674389902789004628618984048004989059347665305163509929678186843331806113082859804035800579751880444434264025057) (172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G027082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((4653972666260168961166390706895472674389902789004628618984048004989059347665305163509929678186843331806113082859804035800579751880444434264025057 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168) * (82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000 : Int) = (115991086571322589555235785569310811737369047384348649947508070073193202739494665973271033375854200279568847881180724902642441125793958718622883036885012187600981 : Int) * 172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168 * 500000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2))))) + ((q11EdgeS005G027082E2LogK : Rat) * L2.lo)) = N3.frac (115991086571322589555235785569310811737369047384348649947508070073193202739494665973271033375854200279568847881180724902642441125793958718622883036885012187600981) (82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3725353467186761050727300981349304847616755599103502373285689704804778442238371024780616097345532425152523238785933834151699095193574326287728640 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (860556650920141802718006526691689419799470543392909048228994321809903820157063706724322318486817990210232868159550715689042490989715669372465315840 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((35970947510890007566185805307460242375505206661974905678258028660841399295895430740902834935164968586236967548791657447669304 : Int) * 3725353467186761050727300981349304847616755599103502373285689704804778442238371024780616097345532425152523238785933834151699095193574326287728640 + (3756035576162951832686633846174193645968942657976117958782367349756192508846340753941067581701296099099625354128142250029 : Int) * 1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165) * (860556650920141802718006526691689419799470543392909048228994321809903820157063706724322318486817990210232868159550715689042490989715669372465315840 : Int) = (23269863331300844805833688822913550655696215169860075572384677676453281704823483271265235751873303668458886187521766177800682786315829373039638683 : Int) * 1330262996377695107354423016625990286174747150995156699900245638878793631788361250798472618948704364111188630299397774812597165 * 3725353467186761050727300981349304847616755599103502373285689704804778442238371024780616097345532425152523238785933834151699095193574326287728640 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2))))) = N3.frac (23269863331300844805833688822913550655696215169860075572384677676453281704823483271265235751873303668458886187521766177800682786315829373039638683) (860556650920141802718006526691689419799470543392909048228994321809903820157063706724322318486817990210232868159550715689042490989715669372465315840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (860556650920141802718006526691689419799470543392909048228994321809903820157063706724322318486817990210232868159550715689042490989715669372465315840 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1129648570320 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((23269863331300844805833688822913550655696215169860075572384677676453281704823483271265235751873303668458886187521766177800682786315829373039638683 : Int) * 1129648570320 + (1 : Int) * 860556650920141802718006526691689419799470543392909048228994321809903820157063706724322318486817990210232868159550715689042490989715669372465315840) * (172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168 : Int) = (4653972666412527256220635549914615622802130835111594313266092118769772113800724514425422552124343234628741374715820736222081840764906604007856159 : Int) * 860556650920141802718006526691689419799470543392909048228994321809903820157063706724322318486817990210232868159550715689042490989715669372465315840 * 1129648570320 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2))))) + ((q11EdgeS005G027082E2LogUp - q11EdgeS005G027082E2LogDown) / q11EdgeS005G027082E2LogDown)) = N3.frac (4653972666412527256220635549914615622802130835111594313266092118769772113800724514425422552124343234628741374715820736222081840764906604007856159) (172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G027082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((4653972666412527256220635549914615622802130835111594313266092118769772113800724514425422552124343234628741374715820736222081840764906604007856159 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168) * (82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000 : Int) = (115991086571395239651842263069934133112977220114214506815394533396375249813539378554733633321876389126878130765421230071798322643274943623875076534731561349392299 : Int) * 172111330184028360543601305338337883959894108678581809645798864361980764031412741344864463697363598042046573631910143137808498197943133874493063168 * 250000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2))))) + ((q11EdgeS005G027082E2LogUp - q11EdgeS005G027082E2LogDown) / q11EdgeS005G027082E2LogDown)) + ((q11EdgeS005G027082E2LogK : Rat) * L2.hi)) = N3.frac (115991086571395239651842263069934133112977220114214506815394533396375249813539378554733633321876389126878130765421230071798322643274943623875076534731561349392299) (82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (1553978089737 : Int) * 82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000 ≤ (115991086571322589555235785569310811737369047384348649947508070073193202739494665973271033375854200279568847881180724902642441125793958718622883036885012187600981 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (115991086571322589555235785569310811737369047384348649947508070073193202739494665973271033375854200279568847881180724902642441125793958718622883036885012187600981 : Int) * 1099511627776 < ((1553978089737 : Int)+1) * 82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2))))) + ((q11EdgeS005G027082E2LogK : Rat) * L2.lo))) = N3.frac (1553978089737) 1099511627776 := root129_rdn_cert (1553978089737 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((1553978089739 : Int)-1) * 82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000 < (115991086571395239651842263069934133112977220114214506815394533396375249813539378554733633321876389126878130765421230071798322643274943623875076534731561349392299 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (115991086571395239651842263069934133112977220114214506815394533396375249813539378554733633321876389126878130765421230071798322643274943623875076534731561349392299 : Int) * 1099511627776 ≤ (1553978089739 : Int) * 82069077579511814376640942258042280178019575442591576407336647206297285094934817001754981850320624371550833526568481034187554453822676598784000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2))))) + ((q11EdgeS005G027082E2LogUp - q11EdgeS005G027082E2LogDown) / q11EdgeS005G027082E2LogDown)) + ((q11EdgeS005G027082E2LogK : Rat) * L2.hi))) = N3.frac (1553978089739) 1099511627776 := root129_rup_cert (1553978089739 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G027082E2LogPositive.lo = N3.frac (1553978089737) (1099511627776) := by simp only [q11EdgeS005G027082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G027082E2LogPositive.hi = N3.frac (1553978089739) (1099511627776) := by simp only [q11EdgeS005G027082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1553978089737 : Int) * 1099511627776 = (1553978089737 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2))))) + ((q11EdgeS005G027082E2LogK : Rat) * L2.lo))) = q11EdgeS005G027082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1553978089739 : Int) * 1099511627776 = (1553978089739 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G027082E2LogY * q11EdgeS005G027082E2LogP6) / ((1 : Rat) - (q11EdgeS005G027082E2LogY ^ 2))))) + ((q11EdgeS005G027082E2LogUp - q11EdgeS005G027082E2LogDown) / q11EdgeS005G027082E2LogDown)) + ((q11EdgeS005G027082E2LogK : Rat) * L2.hi))) = q11EdgeS005G027082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G027082E2LogValue : QI := ⟨((1553978089737 : Rat) / 1099511627776), ((1553978089739 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G027082E2LogValue_exact : logI q11EdgeS005G027082E2LogArgument = q11EdgeS005G027082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G027082E2LogArgument q11EdgeS005G027082E2LogK q11EdgeS005G027082E2LogPositive q11EdgeS005G027082E2LogValue q11EdgeS005G027082E2LogK_exact q11EdgeS005G027082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E2LogArgument = N3.frac (771900912620718687731136281597230907977340321) (187827004613660638359783856482271908025000000) := by simp only [q11EdgeS005G027082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (187827004613660638359783856482271908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 187827004613660638359783856482271908025000000 < (771900912620718687731136281597230907977340321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G027082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082E2LogPositive.lo = N3.frac (1553978089737) (1099511627776) := by simp only [q11EdgeS005G027082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G027082E2LogPositive.hi = N3.frac (1553978089739) (1099511627776) := by simp only [q11EdgeS005G027082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G027082E2LogValue.lo = N3.frac (1553978089737) (1099511627776) := by simp only [q11EdgeS005G027082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G027082E2LogValue.hi = N3.frac (1553978089739) (1099511627776) := by simp only [q11EdgeS005G027082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1553978089737 : Int) * 1099511627776 = (1553978089737 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G027082E2LogPositive.lo = q11EdgeS005G027082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1553978089739 : Int) * 1099511627776 = (1553978089739 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G027082E2LogPositive.hi = q11EdgeS005G027082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G027082E2AtanMagnitude : Rat := ((26272739400776793694639 : Rat) / 9035711206075000000000)
def q11EdgeS005G027082E2AtanReduced : Rat := ((9035711206075000000000 : Rat) / 26272739400776793694639)
def q11EdgeS005G027082E2AtanRatio : Rat := ((9870105423523206305361 : Rat) / 114126668809182174778556)
def q11EdgeS005G027082E2AtanDown : Rat := ((23772479723 : Rat) / 274877906944)
def q11EdgeS005G027082E2AtanUp : Rat := ((95089918893 : Rat) / 1099511627776)
def q11EdgeS005G027082E2AtanIndex : Nat := 1
theorem q11EdgeS005G027082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G027082E2AtanArgument = q11EdgeS005G027082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G027082E2AtanArgument = N3.frac (-26272739400776793694639) (9035711206075000000000) := by simp only [q11EdgeS005G027082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-26272739400776793694639 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G027082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G027082E2AtanArgument) = N3.frac (26272739400776793694639) (9035711206075000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-26272739400776793694639) (9035711206075000000000))
  have hBridge8 : q11EdgeS005G027082E2AtanMagnitude = N3.frac (26272739400776793694639) (9035711206075000000000) := by simp only [q11EdgeS005G027082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (26272739400776793694639 : Int) * 9035711206075000000000 = (26272739400776793694639 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G027082E2AtanArgument) = q11EdgeS005G027082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G027082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G027082E2AtanMagnitude = q11EdgeS005G027082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G027082E2AtanMagnitude = N3.frac (26272739400776793694639) (9035711206075000000000) := by simp only [q11EdgeS005G027082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 9035711206075000000000 < (26272739400776793694639 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G027082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (9035711206075000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (26272739400776793694639 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (26272739400776793694639 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 9035711206075000000000 * (26272739400776793694639 : Int) = (9035711206075000000000 : Int) * 1 * (26272739400776793694639 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G027082E2AtanMagnitude) = N3.frac (9035711206075000000000) (26272739400776793694639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G027082E2AtanReduced = N3.frac (9035711206075000000000) (26272739400776793694639) := by simp only [q11EdgeS005G027082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (26272739400776793694639 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (26272739400776793694639 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9035711206075000000000 : Int) * 26272739400776793694639 = (9035711206075000000000 : Int) * 26272739400776793694639 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G027082E2AtanMagnitude) = q11EdgeS005G027082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G027082E2AtanIndex_exact : atIdx q11EdgeS005G027082E2AtanReduced = q11EdgeS005G027082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G027082E2AtanReduced = N3.frac (9035711206075000000000) (26272739400776793694639) := by simp only [q11EdgeS005G027082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (26272739400776793694639 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 26272739400776793694639 ≤ (9035711206075000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G027082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (26272739400776793694639 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (9035711206075000000000 : Int) * 8 < (3 : Int) * 26272739400776793694639 := by decide +kernel
  have hBridge25 : q11EdgeS005G027082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G027082E2AtanIndex]
theorem q11EdgeS005G027082E2AtanRatio_exact : (q11EdgeS005G027082E2AtanReduced - (q11EdgeS005G027082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G027082E2AtanReduced * ((q11EdgeS005G027082E2AtanIndex : Rat) / 4)) = q11EdgeS005G027082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G027082E2AtanReduced = N3.frac (9035711206075000000000) (26272739400776793694639) := by simp only [q11EdgeS005G027082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G027082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G027082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G027082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G027082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (26272739400776793694639 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (105090957603107174778556 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((9035711206075000000000 : Int) * 4 - (1 : Int) * 26272739400776793694639) * (105090957603107174778556 : Int) = (9870105423523206305361 : Int) * 26272739400776793694639 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G027082E2AtanReduced - ((q11EdgeS005G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (9870105423523206305361) (105090957603107174778556) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (26272739400776793694639 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (26272739400776793694639 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9035711206075000000000 : Int) * (1 : Int) * (26272739400776793694639 : Int) = (2258927801518750000000 : Int) * 26272739400776793694639 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G027082E2AtanReduced * ((q11EdgeS005G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (2258927801518750000000) (26272739400776793694639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (26272739400776793694639 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (26272739400776793694639 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 26272739400776793694639 + (2258927801518750000000 : Int) * 1) * (26272739400776793694639 : Int) = (28531667202295543694639 : Int) * 1 * 26272739400776793694639 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G027082E2AtanReduced * ((q11EdgeS005G027082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28531667202295543694639) (26272739400776793694639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (105090957603107174778556 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (26272739400776793694639 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (114126668809182174778556 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (28531667202295543694639 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (9870105423523206305361 : Int) * 26272739400776793694639 * (114126668809182174778556 : Int) = (9870105423523206305361 : Int) * 105090957603107174778556 * (28531667202295543694639 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G027082E2AtanReduced - ((q11EdgeS005G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082E2AtanReduced * ((q11EdgeS005G027082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9870105423523206305361) (114126668809182174778556) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G027082E2AtanRatio = N3.frac (9870105423523206305361) (114126668809182174778556) := by simp only [q11EdgeS005G027082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (114126668809182174778556 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (114126668809182174778556 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (9870105423523206305361 : Int) * 114126668809182174778556 = (9870105423523206305361 : Int) * 114126668809182174778556 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G027082E2AtanReduced - ((q11EdgeS005G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G027082E2AtanReduced * ((q11EdgeS005G027082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G027082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G027082E2AtanDown_exact : rdn q11EdgeS005G027082E2AtanRatio = q11EdgeS005G027082E2AtanDown := by
  have hBridge1 : q11EdgeS005G027082E2AtanRatio = N3.frac (9870105423523206305361) (114126668809182174778556) := by simp only [q11EdgeS005G027082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (114126668809182174778556 : Nat) := by decide +kernel
  have hInt3 : (95089918892 : Int) * 114126668809182174778556 ≤ (9870105423523206305361 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9870105423523206305361 : Int) * 1099511627776 < ((95089918892 : Int)+1) * 114126668809182174778556 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G027082E2AtanRatio) = N3.frac (95089918892) 1099511627776 := root129_rdn_cert (95089918892 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95089918892 : Int) * 274877906944 = (23772479723 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G027082E2AtanRatio) = q11EdgeS005G027082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G027082E2AtanUp_exact : rup q11EdgeS005G027082E2AtanRatio = q11EdgeS005G027082E2AtanUp := by
  have hBridge1 : q11EdgeS005G027082E2AtanRatio = N3.frac (9870105423523206305361) (114126668809182174778556) := by simp only [q11EdgeS005G027082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (114126668809182174778556 : Nat) := by decide +kernel
  have hInt3 : ((95089918893 : Int)-1) * 114126668809182174778556 < (9870105423523206305361 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (9870105423523206305361 : Int) * 1099511627776 ≤ (95089918893 : Int) * 114126668809182174778556 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G027082E2AtanRatio) = N3.frac (95089918893) 1099511627776 := root129_rup_cert (95089918893 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G027082E2AtanUp = N3.frac (95089918893) (1099511627776) := by simp only [q11EdgeS005G027082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (95089918893 : Int) * 1099511627776 = (95089918893 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G027082E2AtanRatio) = q11EdgeS005G027082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G027082E2AtanH0 : Rat := ((8511817906892618196902837818530077746121897901866263913689460999276950890729914339390276811953141056575261498238136893 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G027082E2AtanH1 : Rat := ((37476386541150880320286467772159342644508143679979926686593963560828528341927180095759873988443 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G027082E2AtanH2 : Rat := ((297344090669842593830838625345699401600391381503893506668664311273944653 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G027082E2AtanH3 : Rat := ((561922300994250766097202329700252062262322374799 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G027082E2AtanH4 : Rat := ((826050323855433542199935 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G027082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G027082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G027082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G027082E2AtanP1 : Rat := ((565130792180446156729 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G027082E2AtanP2 : Rat := ((319372812270498622963792614214266831979441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G027082E2AtanP3 : Rat := ((180487410399323801568381396256962273012632645998460519991808489 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G027082E2AtanP4 : Rat := ((101998993217567155789317947798191170301580981511643221880442746584054000402246672481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G027082E2AtanP5 : Rat := ((57642771838651681380741967968648458352344383312755303189061962841470625768107418127335367058225257274649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G027082E2AtanP6 : Rat := ((32575705312653937552321690704229670712618033872440351889271008461754253650450536265577810016338243081359409334775660852463121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G027082E2AtanH6_exact : hsum (-q11EdgeS005G027082E2AtanDown ^ 2) 6 0 = q11EdgeS005G027082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge8 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (-565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G027082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G027082E2AtanH5_exact : hsum (-q11EdgeS005G027082E2AtanDown ^ 2) 5 1 = q11EdgeS005G027082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge8 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (-565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G027082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-565130792180446156729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH6)) = q11EdgeS005G027082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E2AtanDown ^ 2) 5 0 q11EdgeS005G027082E2AtanH6 q11EdgeS005G027082E2AtanH5 q11EdgeS005G027082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2f7faa31a76ac189 : q11EdgeS005G027082E2AtanH4 = N3.frac (826050323855433542199935) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanH4_exact : hsum (-q11EdgeS005G027082E2AtanDown ^ 2) 4 2 = q11EdgeS005G027082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge8 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (-565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E2AtanH4 = N3.frac (826050323855433542199935) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2f7faa31a76ac189
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G027082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-565130792180446156729 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-565130792180446156729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH5) = N3.frac (-565130792180446156729) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-565130792180446156729 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826050323855433542199935 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH5)) = N3.frac (826050323855433542199935) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826050323855433542199935 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826050323855433542199935 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH5)) = q11EdgeS005G027082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E2AtanDown ^ 2) 4 1 q11EdgeS005G027082E2AtanH5 q11EdgeS005G027082E2AtanH4 q11EdgeS005G027082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bbbda561522b64cb : q11EdgeS005G027082E2AtanH3 = N3.frac (561922300994250766097202329700252062262322374799) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanH3_exact : hsum (-q11EdgeS005G027082E2AtanDown ^ 2) 3 3 = q11EdgeS005G027082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge8 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (-565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E2AtanH3 = N3.frac (561922300994250766097202329700252062262322374799) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bbbda561522b64cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E2AtanH4 = N3.frac (826050323855433542199935) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2f7faa31a76ac189
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-565130792180446156729 : Int) * (826050323855433542199935 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-466826473901335257411273457392573106463612615 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH4) = N3.frac (-466826473901335257411273457392573106463612615) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-466826473901335257411273457392573106463612615 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561922300994250766097202329700252062262322374799 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH4)) = N3.frac (561922300994250766097202329700252062262322374799) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561922300994250766097202329700252062262322374799 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561922300994250766097202329700252062262322374799 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH4)) = q11EdgeS005G027082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E2AtanDown ^ 2) 3 2 q11EdgeS005G027082E2AtanH4 q11EdgeS005G027082E2AtanH3 q11EdgeS005G027082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_95cdce00e92d1d78 : q11EdgeS005G027082E2AtanH2 = N3.frac (297344090669842593830838625345699401600391381503893506668664311273944653) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanH2_exact : hsum (-q11EdgeS005G027082E2AtanDown ^ 2) 2 4 = q11EdgeS005G027082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge8 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (-565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E2AtanH2 = N3.frac (297344090669842593830838625345699401600391381503893506668664311273944653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_95cdce00e92d1d78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E2AtanH3 = N3.frac (561922300994250766097202329700252062262322374799) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bbbda561522b64cb
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-565130792180446156729 : Int) * (561922300994250766097202329700252062262322374799 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-317559595104740042485847587834852661779455170647272200362503833872471 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH3) = N3.frac (-317559595104740042485847587834852661779455170647272200362503833872471) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-317559595104740042485847587834852661779455170647272200362503833872471 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297344090669842593830838625345699401600391381503893506668664311273944653 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH3)) = N3.frac (297344090669842593830838625345699401600391381503893506668664311273944653) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297344090669842593830838625345699401600391381503893506668664311273944653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297344090669842593830838625345699401600391381503893506668664311273944653 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH3)) = q11EdgeS005G027082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E2AtanDown ^ 2) 2 3 q11EdgeS005G027082E2AtanH3 q11EdgeS005G027082E2AtanH2 q11EdgeS005G027082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4471736f1c2bfe2c : q11EdgeS005G027082E2AtanH1 = N3.frac (37476386541150880320286467772159342644508143679979926686593963560828528341927180095759873988443) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanH1_exact : hsum (-q11EdgeS005G027082E2AtanDown ^ 2) 1 5 = q11EdgeS005G027082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge8 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (-565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E2AtanH1 = N3.frac (37476386541150880320286467772159342644508143679979926686593963560828528341927180095759873988443) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4471736f1c2bfe2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E2AtanH2 = N3.frac (297344090669842593830838625345699401600391381503893506668664311273944653) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_95cdce00e92d1d78
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-565130792180446156729 : Int) * (297344090669842593830838625345699401600391381503893506668664311273944653 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-168038301510422553954408549645965771722992234966575225161911943240438077699282234509309520037 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH2) = N3.frac (-168038301510422553954408549645965771722992234966575225161911943240438077699282234509309520037) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-168038301510422553954408549645965771722992234966575225161911943240438077699282234509309520037 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37476386541150880320286467772159342644508143679979926686593963560828528341927180095759873988443 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH2)) = N3.frac (37476386541150880320286467772159342644508143679979926686593963560828528341927180095759873988443) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37476386541150880320286467772159342644508143679979926686593963560828528341927180095759873988443 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37476386541150880320286467772159342644508143679979926686593963560828528341927180095759873988443 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH2)) = q11EdgeS005G027082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E2AtanDown ^ 2) 1 4 q11EdgeS005G027082E2AtanH2 q11EdgeS005G027082E2AtanH1 q11EdgeS005G027082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dbe3393e325f0834 : q11EdgeS005G027082E2AtanH0 = N3.frac (8511817906892618196902837818530077746121897901866263913689460999276950890729914339390276811953141056575261498238136893) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanH0_exact : hsum (-q11EdgeS005G027082E2AtanDown ^ 2) 0 6 = q11EdgeS005G027082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge8 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (-565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G027082E2AtanH0 = N3.frac (8511817906892618196902837818530077746121897901866263913689460999276950890729914339390276811953141056575261498238136893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dbe3393e325f0834
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G027082E2AtanH1 = N3.frac (37476386541150880320286467772159342644508143679979926686593963560828528341927180095759873988443) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4471736f1c2bfe2c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-565130792180446156729 : Int) * (37476386541150880320286467772159342644508143679979926686593963560828528341927180095759873988443 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-21179060014061207506341803157273618540683133893909380338091291080013230409950333644125223870373486886923875912682947 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH1) = N3.frac (-21179060014061207506341803157273618540683133893909380338091291080013230409950333644125223870373486886923875912682947) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-21179060014061207506341803157273618540683133893909380338091291080013230409950333644125223870373486886923875912682947 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8511817906892618196902837818530077746121897901866263913689460999276950890729914339390276811953141056575261498238136893 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH1)) = N3.frac (8511817906892618196902837818530077746121897901866263913689460999276950890729914339390276811953141056575261498238136893) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8511817906892618196902837818530077746121897901866263913689460999276950890729914339390276811953141056575261498238136893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8511817906892618196902837818530077746121897901866263913689460999276950890729914339390276811953141056575261498238136893 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G027082E2AtanDown ^ 2)) * q11EdgeS005G027082E2AtanH1)) = q11EdgeS005G027082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G027082E2AtanDown ^ 2) 0 5 q11EdgeS005G027082E2AtanH1 q11EdgeS005G027082E2AtanH0 q11EdgeS005G027082E2AtanH1_exact hBridge33
theorem q11EdgeS005G027082E2AtanP0_exact : (q11EdgeS005G027082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G027082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G027082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G027082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d97802bff166d65 : q11EdgeS005G027082E2AtanP1 = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanP1_exact : (q11EdgeS005G027082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G027082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G027082E2AtanP1 = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6d97802bff166d65
  have hBridge2 : q11EdgeS005G027082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G027082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge10 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (565130792180446156729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E2AtanP0 * (q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (565130792180446156729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (565130792180446156729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E2AtanP0 * (q11EdgeS005G027082E2AtanDown ^ 2)) = q11EdgeS005G027082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2AtanDown ^ 2) 0 q11EdgeS005G027082E2AtanP0 q11EdgeS005G027082E2AtanP1 q11EdgeS005G027082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cc9bcd067e2cc69f : q11EdgeS005G027082E2AtanP2 = N3.frac (319372812270498622963792614214266831979441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanP2_exact : (q11EdgeS005G027082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G027082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G027082E2AtanP2 = N3.frac (319372812270498622963792614214266831979441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cc9bcd067e2cc69f
  have hBridge2 : q11EdgeS005G027082E2AtanP1 = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6d97802bff166d65
  have hBridge3 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge10 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (565130792180446156729 : Int) * (565130792180446156729 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (319372812270498622963792614214266831979441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E2AtanP1 * (q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (319372812270498622963792614214266831979441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (319372812270498622963792614214266831979441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (319372812270498622963792614214266831979441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E2AtanP1 * (q11EdgeS005G027082E2AtanDown ^ 2)) = q11EdgeS005G027082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2AtanDown ^ 2) 1 q11EdgeS005G027082E2AtanP1 q11EdgeS005G027082E2AtanP2 q11EdgeS005G027082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a07bd9a1306e582c : q11EdgeS005G027082E2AtanP3 = N3.frac (180487410399323801568381396256962273012632645998460519991808489) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanP3_exact : (q11EdgeS005G027082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G027082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G027082E2AtanP3 = N3.frac (180487410399323801568381396256962273012632645998460519991808489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a07bd9a1306e582c
  have hBridge2 : q11EdgeS005G027082E2AtanP2 = N3.frac (319372812270498622963792614214266831979441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_cc9bcd067e2cc69f
  have hBridge3 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge10 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (319372812270498622963792614214266831979441 : Int) * (565130792180446156729 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (180487410399323801568381396256962273012632645998460519991808489 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E2AtanP2 * (q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (180487410399323801568381396256962273012632645998460519991808489) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180487410399323801568381396256962273012632645998460519991808489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (180487410399323801568381396256962273012632645998460519991808489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E2AtanP2 * (q11EdgeS005G027082E2AtanDown ^ 2)) = q11EdgeS005G027082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2AtanDown ^ 2) 2 q11EdgeS005G027082E2AtanP2 q11EdgeS005G027082E2AtanP3 q11EdgeS005G027082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fb500111d9f09669 : q11EdgeS005G027082E2AtanP4 = N3.frac (101998993217567155789317947798191170301580981511643221880442746584054000402246672481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanP4_exact : (q11EdgeS005G027082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G027082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G027082E2AtanP4 = N3.frac (101998993217567155789317947798191170301580981511643221880442746584054000402246672481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fb500111d9f09669
  have hBridge2 : q11EdgeS005G027082E2AtanP3 = N3.frac (180487410399323801568381396256962273012632645998460519991808489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a07bd9a1306e582c
  have hBridge3 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge10 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180487410399323801568381396256962273012632645998460519991808489 : Int) * (565130792180446156729 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (101998993217567155789317947798191170301580981511643221880442746584054000402246672481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E2AtanP3 * (q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (101998993217567155789317947798191170301580981511643221880442746584054000402246672481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101998993217567155789317947798191170301580981511643221880442746584054000402246672481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (101998993217567155789317947798191170301580981511643221880442746584054000402246672481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E2AtanP3 * (q11EdgeS005G027082E2AtanDown ^ 2)) = q11EdgeS005G027082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2AtanDown ^ 2) 3 q11EdgeS005G027082E2AtanP3 q11EdgeS005G027082E2AtanP4 q11EdgeS005G027082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f7c66f41f50b01b3 : q11EdgeS005G027082E2AtanP5 = N3.frac (57642771838651681380741967968648458352344383312755303189061962841470625768107418127335367058225257274649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanP5_exact : (q11EdgeS005G027082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G027082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G027082E2AtanP5 = N3.frac (57642771838651681380741967968648458352344383312755303189061962841470625768107418127335367058225257274649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f7c66f41f50b01b3
  have hBridge2 : q11EdgeS005G027082E2AtanP4 = N3.frac (101998993217567155789317947798191170301580981511643221880442746584054000402246672481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fb500111d9f09669
  have hBridge3 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge10 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101998993217567155789317947798191170301580981511643221880442746584054000402246672481 : Int) * (565130792180446156729 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (57642771838651681380741967968648458352344383312755303189061962841470625768107418127335367058225257274649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E2AtanP4 * (q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (57642771838651681380741967968648458352344383312755303189061962841470625768107418127335367058225257274649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57642771838651681380741967968648458352344383312755303189061962841470625768107418127335367058225257274649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (57642771838651681380741967968648458352344383312755303189061962841470625768107418127335367058225257274649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E2AtanP4 * (q11EdgeS005G027082E2AtanDown ^ 2)) = q11EdgeS005G027082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2AtanDown ^ 2) 4 q11EdgeS005G027082E2AtanP4 q11EdgeS005G027082E2AtanP5 q11EdgeS005G027082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e18b53c2f0122ce8 : q11EdgeS005G027082E2AtanP6 = N3.frac (32575705312653937552321690704229670712618033872440351889271008461754253650450536265577810016338243081359409334775660852463121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanP6_exact : (q11EdgeS005G027082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G027082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G027082E2AtanP6 = N3.frac (32575705312653937552321690704229670712618033872440351889271008461754253650450536265577810016338243081359409334775660852463121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e18b53c2f0122ce8
  have hBridge2 : q11EdgeS005G027082E2AtanP5 = N3.frac (57642771838651681380741967968648458352344383312755303189061962841470625768107418127335367058225257274649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f7c66f41f50b01b3
  have hBridge3 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23772479723 : Int) * (23772479723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (565130792180446156729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G027082E2AtanDown ^ 2) = (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanDown) := pow_two q11EdgeS005G027082E2AtanDown
  have hBridge10 : (q11EdgeS005G027082E2AtanDown ^ 2) = N3.frac (565130792180446156729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57642771838651681380741967968648458352344383312755303189061962841470625768107418127335367058225257274649 : Int) * (565130792180446156729 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (32575705312653937552321690704229670712618033872440351889271008461754253650450536265577810016338243081359409334775660852463121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G027082E2AtanP5 * (q11EdgeS005G027082E2AtanDown ^ 2)) = N3.frac (32575705312653937552321690704229670712618033872440351889271008461754253650450536265577810016338243081359409334775660852463121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32575705312653937552321690704229670712618033872440351889271008461754253650450536265577810016338243081359409334775660852463121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (32575705312653937552321690704229670712618033872440351889271008461754253650450536265577810016338243081359409334775660852463121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G027082E2AtanP5 * (q11EdgeS005G027082E2AtanDown ^ 2)) = q11EdgeS005G027082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G027082E2AtanDown ^ 2) 5 q11EdgeS005G027082E2AtanP5 q11EdgeS005G027082E2AtanP6 q11EdgeS005G027082E2AtanP5_exact hBridge19
def q11EdgeS005G027082E2AtanSeries : QI := ⟨((198755809934925293859049134833987104938224963939952912584788065206334481508888591614633042251289388144351362164268046299082049846152022098159395214374157 : Rat) / (45045 * 2 ^ 494)), ((198755809937026049309233925926116985779720941337591178397337724333915119705246541089451681191823090118329297452125619514242287929615488224261839956560627 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G027082E2AtanShifted : QI := ⟨((72780916541755525110298988408583247335359305138093607797599881478466868437866353636900656200663118328435837299629282591084324903148926362420219215975953566566158402941 : Rat) / (4295825958251953125 * 2 ^ 494)), ((72780916541955868762527591756364064776890174760973898871557526575980634356257489695678485588316370895762892129585166498295119916330364985591931444843593011424253999747 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G027082E2AtanPositive : QI := ⟨((272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693 : Rat) / (4295825958251953125 * 2 ^ 494)), ((272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G027082E2AtanValue : QI := ⟨((-1362898033601 : Rat) / 1099511627776), ((-1362898033599 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6720fac3a7f195e2 : q11EdgeS005G027082E2AtanSeries.lo = N3.frac (198755809934925293859049134833987104938224963939952912584788065206334481508888591614633042251289388144351362164268046299082049846152022098159395214374157) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00a200cb1cadb8c9 : q11EdgeS005G027082E2AtanSeries.hi = N3.frac (198755809937026049309233925926116985779720941337591178397337724333915119705246541089451681191823090118329297452125619514242287929615488224261839956560627) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanSeries_exact : atser q11EdgeS005G027082E2AtanRatio = q11EdgeS005G027082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G027082E2AtanRatio q11EdgeS005G027082E2AtanDown q11EdgeS005G027082E2AtanUp q11EdgeS005G027082E2AtanH0 q11EdgeS005G027082E2AtanP6 q11EdgeS005G027082E2AtanSeries
    q11EdgeS005G027082E2AtanDown_exact q11EdgeS005G027082E2AtanUp_exact q11EdgeS005G027082E2AtanH0_exact q11EdgeS005G027082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E2AtanDown = N3.frac (23772479723) (274877906944) := by simp only [q11EdgeS005G027082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082E2AtanUp = N3.frac (95089918893) (1099511627776) := by simp only [q11EdgeS005G027082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G027082E2AtanH0 = N3.frac (8511817906892618196902837818530077746121897901866263913689460999276950890729914339390276811953141056575261498238136893) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dbe3393e325f0834
  have hBridge7 : q11EdgeS005G027082E2AtanP6 = N3.frac (32575705312653937552321690704229670712618033872440351889271008461754253650450536265577810016338243081359409334775660852463121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_e18b53c2f0122ce8
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (23772479723 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G027082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23772479723 : Int) * (8511817906892618196902837818530077746121897901866263913689460999276950890729914339390276811953141056575261498238136893 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (202347018597473068024253533442163826885296359758392002745949333724110632711143677302682295695513129793594199790288709514140720639 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanH0) = N3.frac (202347018597473068024253533442163826885296359758392002745949333724110632711143677302682295695513129793594199790288709514140720639) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23772479723 : Int) * (32575705312653937552321690704229670712618033872440351889271008461754253650450536265577810016338243081359409334775660852463121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (774405294007489105778675643839377437350679170476715433814679789908814415914334103187924631492147182361061597686211316369104438577795483 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanP6) = N3.frac (774405294007489105778675643839377437350679170476715433814679789908814415914334103187924631492147182361061597686211316369104438577795483) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (774405294007489105778675643839377437350679170476715433814679789908814415914334103187924631492147182361061597686211316369104438577795483 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (774405294007489105778675643839377437350679170476715433814679789908814415914334103187924631492147182361061597686211316369104438577795483 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanP6) / (13 : Rat)) = N3.frac (774405294007489105778675643839377437350679170476715433814679789908814415914334103187924631492147182361061597686211316369104438577795483) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((202347018597473068024253533442163826885296359758392002745949333724110632711143677302682295695513129793594199790288709514140720639 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (774405294007489105778675643839377437350679170476715433814679789908814415914334103187924631492147182361061597686211316369104438577795483 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198755809934925293859049134833987104938224963939952912584788065206334481508888591614633042251289388144351362164268046299082049846152022098159395214374157 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanH0) - ((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanP6) / (13 : Rat))) = N3.frac (198755809934925293859049134833987104938224963939952912584788065206334481508888591614633042251289388144351362164268046299082049846152022098159395214374157) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((202347018597473068024253533442163826885296359758392002745949333724110632711143677302682295695513129793594199790288709514140720639 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (774405294007489105778675643839377437350679170476715433814679789908814415914334103187924631492147182361061597686211316369104438577795483 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198755809934930660487736606733490151160436770825593752791439468844290817239832659698535328586624480462047602744241808455954015290574459991918739337071347 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanH0) + ((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanP6) / (13 : Rat))) = N3.frac (198755809934930660487736606733490151160436770825593752791439468844290817239832659698535328586624480462047602744241808455954015290574459991918739337071347) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((95089918893 : Int) * 274877906944 - (23772479723 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G027082E2AtanUp - q11EdgeS005G027082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((198755809934930660487736606733490151160436770825593752791439468844290817239832659698535328586624480462047602744241808455954015290574459991918739337071347 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198755809937026049309233925926116985779720941337591178397337724333915119705246541089451681191823090118329297452125619514242287929615488224261839956560627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanH0) + ((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G027082E2AtanUp - q11EdgeS005G027082E2AtanDown)) = N3.frac (198755809937026049309233925926116985779720941337591178397337724333915119705246541089451681191823090118329297452125619514242287929615488224261839956560627) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G027082E2AtanSeries.lo = N3.frac (198755809934925293859049134833987104938224963939952912584788065206334481508888591614633042251289388144351362164268046299082049846152022098159395214374157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6720fac3a7f195e2
  have hBridge52 : q11EdgeS005G027082E2AtanSeries.hi = N3.frac (198755809937026049309233925926116985779720941337591178397337724333915119705246541089451681191823090118329297452125619514242287929615488224261839956560627) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00a200cb1cadb8c9
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (198755809934925293859049134833987104938224963939952912584788065206334481508888591614633042251289388144351362164268046299082049846152022098159395214374157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (198755809934925293859049134833987104938224963939952912584788065206334481508888591614633042251289388144351362164268046299082049846152022098159395214374157 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanH0) - ((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanP6) / (13 : Rat))) = q11EdgeS005G027082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (198755809937026049309233925926116985779720941337591178397337724333915119705246541089451681191823090118329297452125619514242287929615488224261839956560627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (198755809937026049309233925926116985779720941337591178397337724333915119705246541089451681191823090118329297452125619514242287929615488224261839956560627 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanH0) + ((q11EdgeS005G027082E2AtanDown * q11EdgeS005G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G027082E2AtanUp - q11EdgeS005G027082E2AtanDown)) = q11EdgeS005G027082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bf0682e6a7b6d451 : q11EdgeS005G027082E2AtanShifted.lo = N3.frac (72780916541755525110298988408583247335359305138093607797599881478466868437866353636900656200663118328435837299629282591084324903148926362420219215975953566566158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13663ad834e174a9 : q11EdgeS005G027082E2AtanShifted.hi = N3.frac (72780916541955868762527591756364064776890174760973898871557526575980634356257489695678485588316370895762892129585166498295119916330364985591931444843593011424253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanShifted_exact : atanS q11EdgeS005G027082E2AtanReduced = q11EdgeS005G027082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G027082E2AtanReduced q11EdgeS005G027082E2AtanRatio q11EdgeS005G027082E2AtanIndex q11EdgeS005G027082E2AtanSeries q11EdgeS005G027082E2AtanShifted
    q11EdgeS005G027082E2AtanIndex_exact q11EdgeS005G027082E2AtanRatio_exact q11EdgeS005G027082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G027082E2AtanSeries.lo = N3.frac (198755809934925293859049134833987104938224963939952912584788065206334481508888591614633042251289388144351362164268046299082049846152022098159395214374157) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6720fac3a7f195e2
  have hBridge9 : q11EdgeS005G027082E2AtanSeries.hi = N3.frac (198755809937026049309233925926116985779720941337591178397337724333915119705246541089451681191823090118329297452125619514242287929615488224261839956560627) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00a200cb1cadb8c9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (198755809934925293859049134833987104938224963939952912584788065206334481508888591614633042251289388144351362164268046299082049846152022098159395214374157 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (72780916541755525110298988408583247335359305138093607797599881478466868437866353636900656200663118328435837299629282591084324903148926362420219215975953566566158402941 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G027082E2AtanSeries.lo) = N3.frac (72780916541755525110298988408583247335359305138093607797599881478466868437866353636900656200663118328435837299629282591084324903148926362420219215975953566566158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (198755809937026049309233925926116985779720941337591178397337724333915119705246541089451681191823090118329297452125619514242287929615488224261839956560627 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (72780916541955868762527591756364064776890174760973898871557526575980634356257489695678485588316370895762892129585166498295119916330364985591931444843593011424253999747 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G027082E2AtanSeries.hi) = N3.frac (72780916541955868762527591756364064776890174760973898871557526575980634356257489695678485588316370895762892129585166498295119916330364985591931444843593011424253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G027082E2AtanShifted.lo = N3.frac (72780916541755525110298988408583247335359305138093607797599881478466868437866353636900656200663118328435837299629282591084324903148926362420219215975953566566158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf0682e6a7b6d451
  have hBridge21 : q11EdgeS005G027082E2AtanShifted.hi = N3.frac (72780916541955868762527591756364064776890174760973898871557526575980634356257489695678485588316370895762892129585166498295119916330364985591931444843593011424253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_13663ad834e174a9
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (72780916541755525110298988408583247335359305138093607797599881478466868437866353636900656200663118328435837299629282591084324903148926362420219215975953566566158402941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (72780916541755525110298988408583247335359305138093607797599881478466868437866353636900656200663118328435837299629282591084324903148926362420219215975953566566158402941 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G027082E2AtanSeries.lo) = q11EdgeS005G027082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (72780916541955868762527591756364064776890174760973898871557526575980634356257489695678485588316370895762892129585166498295119916330364985591931444843593011424253999747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (72780916541955868762527591756364064776890174760973898871557526575980634356257489695678485588316370895762892129585166498295119916330364985591931444843593011424253999747 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G027082E2AtanSeries.hi) = q11EdgeS005G027082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G027082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_765dc0ef304dec18 : q11EdgeS005G027082E2AtanPositive.lo = N3.frac (272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f4112b4f16bda5bc : q11EdgeS005G027082E2AtanPositive.hi = N3.frac (272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G027082E2AtanPositive_exact : atanP q11EdgeS005G027082E2AtanMagnitude = q11EdgeS005G027082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G027082E2AtanMagnitude q11EdgeS005G027082E2AtanReduced q11EdgeS005G027082E2AtanShifted q11EdgeS005G027082E2AtanPositive
    q11EdgeS005G027082E2AtanReduced_exact q11EdgeS005G027082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E2AtanMagnitude = N3.frac (26272739400776793694639) (9035711206075000000000) := by simp only [q11EdgeS005G027082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 9035711206075000000000 < (26272739400776793694639 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G027082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G027082E2AtanShifted.lo = N3.frac (72780916541755525110298988408583247335359305138093607797599881478466868437866353636900656200663118328435837299629282591084324903148926362420219215975953566566158402941) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bf0682e6a7b6d451
  have hBridge24 : q11EdgeS005G027082E2AtanShifted.hi = N3.frac (72780916541955868762527591756364064776890174760973898871557526575980634356257489695678485588316370895762892129585166498295119916330364985591931444843593011424253999747) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_13663ad834e174a9
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (72780916541955868762527591756364064776890174760973898871557526575980634356257489695678485588316370895762892129585166498295119916330364985591931444843593011424253999747 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082E2AtanShifted.hi) = N3.frac (272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (72780916541755525110298988408583247335359305138093607797599881478466868437866353636900656200663118328435837299629282591084324903148926362420219215975953566566158402941 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082E2AtanShifted.lo) = N3.frac (272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G027082E2AtanPositive.lo = N3.frac (272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_765dc0ef304dec18
  have hBridge46 : q11EdgeS005G027082E2AtanPositive.hi = N3.frac (272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4112b4f16bda5bc
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G027082E2AtanShifted.hi) = q11EdgeS005G027082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G027082E2AtanShifted.lo) = q11EdgeS005G027082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G027082E2AtanValue_exact : atanI q11EdgeS005G027082E2AtanArgument = q11EdgeS005G027082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G027082E2AtanArgument q11EdgeS005G027082E2AtanMagnitude q11EdgeS005G027082E2AtanPositive q11EdgeS005G027082E2AtanValue
    q11EdgeS005G027082E2AtanMagnitude_exact q11EdgeS005G027082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E2AtanArgument = N3.frac (-26272739400776793694639) (9035711206075000000000) := by simp only [q11EdgeS005G027082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (9035711206075000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-26272739400776793694639 : Int) * 1 < (0 : Int) * 9035711206075000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G027082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G027082E2AtanPositive.lo = N3.frac (272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_765dc0ef304dec18
  have hBridge10 : q11EdgeS005G027082E2AtanPositive.hi = N3.frac (272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f4112b4f16bda5bc
  have hBridge11 : (-q11EdgeS005G027082E2AtanPositive.hi) = N3.frac (-272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-1362898033601 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (-272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 66992868941909577318171313559008672275115332576643825540720024716353342509668388483833162833257474970110699439886320796873776940680602115274166443618464082281036251136 rfl
  have hInt14 : (-272350435681111739190981593063213672251847608078001454693602199473978133177804552108822459021931196994038333573718584998950578098680981935631270191431831609301645163139 : Int) * 1099511627776 < ((-1362898033601 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 152724573947127719654616260216043165603705922636393089288109233481029266826482146451040569061265956031286806985682056278634745035059305402884960084381535917718963748863 rfl
  have hBridge15 : (rdn (-q11EdgeS005G027082E2AtanPositive.hi)) = N3.frac (-1362898033601) 1099511627776 := root129_rdn_cert (-1362898033601 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G027082E2AtanPositive.lo) = N3.frac (-272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-1362898033599 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (-272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67555602437242213739441934890078910890598847304076541136126501416155966675111978176922325041435988939366323901137082727572740279320966618946609668682354496822398943231 rfl
  have hInt19 : (-272350435680911395537654402500987668325452800586245904430250448100399182685269269759057716587597191752036910084290083936732795553371701427082015352685492626852753933693 : Int) * 1099511627776 ≤ (-1362898033599 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 152161840451795083233345638884972926988222407908960373692702756781226642661038556757951406853087442062031182524431294347935781696418940899212516859317645503177601056768 rfl
  have hBridge20 : (rup (-q11EdgeS005G027082E2AtanPositive.lo)) = N3.frac (-1362898033599) 1099511627776 := root129_rup_cert (-1362898033599 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G027082E2AtanValue.lo = N3.frac (-1362898033601) (1099511627776) := by simp only [q11EdgeS005G027082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G027082E2AtanValue.hi = N3.frac (-1362898033599) (1099511627776) := by simp only [q11EdgeS005G027082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1362898033601 : Int) * 1099511627776 = (-1362898033601 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G027082E2AtanPositive.hi)) = q11EdgeS005G027082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1362898033599 : Int) * 1099511627776 = (-1362898033599 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G027082E2AtanPositive.lo)) = q11EdgeS005G027082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G027082E2 : EV := ⟨⟨((-8758668077 : Rat) / 34359738368), ((-280277378459 : Rat) / 1099511627776)⟩, ⟨((1553978089737 : Rat) / 2199023255552), ((1553978089739 : Rat) / 2199023255552)⟩, ⟨((-1362898033601 : Rat) / 1099511627776), ((-1362898033599 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G027082E2AtU_exact : edge q11EdgeS005G027082E2U q11EdgeS005G027082Y = q11EdgeS005G027082E2 := by
  refine q11Edge082_exact q11EdgeS005G027082E2U q11EdgeS005G027082Y q11EdgeS005G027082E2LogArgument q11EdgeS005G027082E2AtanArgument q11EdgeS005G027082E2LogValue q11EdgeS005G027082E2AtanValue q11EdgeS005G027082E2
    q11EdgeS005G027082E2LogArgument_exact q11EdgeS005G027082E2AtanArgument_exact q11EdgeS005G027082E2LogValue_exact q11EdgeS005G027082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G027082E2U = N3.frac (-26272739400776793694639) (13704999256244439445000) := by simp only [q11EdgeS005G027082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (13704999256244439445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-26272739400776793694639 : Int) * 1 < (0 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G027082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (2740999851248887889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 2740999851248887889 ≤ (1807142241215000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G027082E2LogValue.lo = N3.frac (1553978089737) (1099511627776) := by simp only [q11EdgeS005G027082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G027082E2LogValue.hi = N3.frac (1553978089739) (1099511627776) := by simp only [q11EdgeS005G027082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1553978089737 : Int) * (2199023255552 : Int) = (1553978089737 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.lo) = N3.frac (1553978089737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1553978089739 : Int) * (2199023255552 : Int) = (1553978089739 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.hi) = N3.frac (1553978089739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G027082E2AtanValue.lo = N3.frac (-1362898033601) (1099511627776) := by simp only [q11EdgeS005G027082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G027082E2AtanValue.hi = N3.frac (-1362898033599) (1099511627776) := by simp only [q11EdgeS005G027082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1553978089739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-645045165813 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.hi) - (1 : Rat)) = N3.frac (-645045165813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-26272739400776793694639 : Int) * (-645045165813 : Int) * (30137612081804385893441224048640000 : Int) = (16947103543135805149760906644176507 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.hi) - (1 : Rat))) = N3.frac (16947103543135805149760906644176507) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (1807142241215000000 : Int) * (-1362898033601 : Int) * (47090018877819352958501912576 : Int) = (-38483603234206679954143984375 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G027082Y * q11EdgeS005G027082E2AtanValue.lo) = N3.frac (-38483603234206679954143984375) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (30137612081804385893441224048640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((16947103543135805149760906644176507 : Int) * 47090018877819352958501912576 + (-38483603234206679954143984375 : Int) * 30137612081804385893441224048640000) * (30137612081804385893441224048640000 : Int) = (-7682402526756470020891243355823493 : Int) * 30137612081804385893441224048640000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E2AtanValue.lo)) = N3.frac (-7682402526756470020891243355823493) (30137612081804385893441224048640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1553978089737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-645045165815 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.lo) - (1 : Rat)) = N3.frac (-645045165815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (6027522416360877178688244809728000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-26272739400776793694639 : Int) * (-645045165815 : Int) * (6027522416360877178688244809728000 : Int) = (3389420708637670125712492046313157 : Int) * 13704999256244439445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.lo) - (1 : Rat))) = N3.frac (3389420708637670125712492046313157) (6027522416360877178688244809728000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (1807142241215000000 : Int) * (-1362898033599 : Int) * (47090018877819352958501912576 : Int) = (-38483603234150206759106015625 : Int) * 2740999851248887889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G027082Y * q11EdgeS005G027082E2AtanValue.hi) = N3.frac (-38483603234150206759106015625) (47090018877819352958501912576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6027522416360877178688244809728000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (47090018877819352958501912576 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (6027522416360877178688244809728000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3389420708637670125712492046313157 : Int) * 47090018877819352958501912576 + (-38483603234150206759106015625 : Int) * 6027522416360877178688244809728000) * (6027522416360877178688244809728000 : Int) = (-1536480505333556339453077953686843 : Int) * 6027522416360877178688244809728000 * 47090018877819352958501912576 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E2AtanValue.hi)) = N3.frac (-1536480505333556339453077953686843) (6027522416360877178688244809728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (30137612081804385893441224048640000 : Nat) := by decide +kernel
  have hInt79 : (-280277378464 : Int) * 30137612081804385893441224048640000 ≤ (-7682402526756470020891243355823493 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-7682402526756470020891243355823493 : Int) * 1099511627776 < ((-280277378464 : Int)+1) * 30137612081804385893441224048640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E2AtanValue.lo))) = N3.frac (-280277378464) 1099511627776 := root129_rdn_cert (-280277378464 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6027522416360877178688244809728000 : Nat) := by decide +kernel
  have hInt83 : ((-280277378459 : Int)-1) * 6027522416360877178688244809728000 < (-1536480505333556339453077953686843 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-1536480505333556339453077953686843 : Int) * 1099511627776 ≤ (-280277378459 : Int) * 6027522416360877178688244809728000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E2AtanValue.hi))) = N3.frac (-280277378459) 1099511627776 := root129_rup_cert (-280277378459 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G027082E2.g.lo = N3.frac (-8758668077) (34359738368) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-280277378464 : Int) * 34359738368 = (-8758668077 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E2AtanValue.lo))) = q11EdgeS005G027082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G027082E2.g.hi = N3.frac (-280277378459) (1099511627776) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-280277378459 : Int) * 1099511627776 = (-280277378459 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G027082Y * q11EdgeS005G027082E2AtanValue.hi))) = q11EdgeS005G027082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G027082E2.l.lo = N3.frac (1553978089737) (2199023255552) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1553978089737 : Int) * 2199023255552 = (1553978089737 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.lo) = q11EdgeS005G027082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G027082E2.l.hi = N3.frac (1553978089739) (2199023255552) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1553978089739 : Int) * 2199023255552 = (1553978089739 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G027082E2LogValue.hi) = q11EdgeS005G027082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G027082E2.a.lo = N3.frac (-1362898033601) (1099511627776) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1362898033601 : Int) * 1099511627776 = (-1362898033601 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G027082E2AtanValue.lo = q11EdgeS005G027082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G027082E2.a.hi = N3.frac (-1362898033599) (1099511627776) := by simp only [q11EdgeS005G027082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-1362898033599 : Int) * 1099511627776 = (-1362898033599 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G027082E2AtanValue.hi = q11EdgeS005G027082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G027082E2_exact : edge (q11EdgeS005G027082X - 2) q11EdgeS005G027082Y = q11EdgeS005G027082E2 := by
  rw [q11EdgeS005G027082E2U_exact]
  exact q11EdgeS005G027082E2AtU_exact

end Li2Lean.P0.Q11Data
end
