/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G009.Coordinates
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

def q11EdgeS005G009082E2U : Rat := ((-162912320776522874639 : Rat) / 168657192715339445000)
def q11EdgeS005G009082E2LogArgument : Rat := ((63631039246613904146856642297616109380321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082E2AtanArgument : Rat := ((-162912320776522874639 : Rat) / 192589239018750000000)
theorem q11EdgeS005G009082E2U_exact : q11EdgeS005G009082X - 2 = q11EdgeS005G009082E2U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 1 - (2 : Int) * 168657192715339445000) * (168657192715339445000 : Int) = (-162912320776522874639 : Int) * 168657192715339445000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X - (2 : Rat)) = N3.frac (-162912320776522874639) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082E2U = N3.frac (-162912320776522874639) (168657192715339445000) := by simp only [q11EdgeS005G009082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-162912320776522874639 : Int) * 168657192715339445000 = (-162912320776522874639 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X - (2 : Rat)) = q11EdgeS005G009082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082E2LogArgument_exact : q11EdgeS005G009082E2U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082E2LogArgument := by
  have hBridge1 : q11EdgeS005G009082E2U = N3.frac (-162912320776522874639) (168657192715339445000) := by simp only [q11EdgeS005G009082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-162912320776522874639 : Int) * (-162912320776522874639 : Int) * (28445248654619148752787401572908025000000 : Int) = (26540424260792686684005079797616109380321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E2U * q11EdgeS005G009082E2U) = N3.frac (26540424260792686684005079797616109380321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2U ^ 2) = (q11EdgeS005G009082E2U * q11EdgeS005G009082E2U) := pow_two q11EdgeS005G009082E2U
  have hBridge8 : (q11EdgeS005G009082E2U ^ 2) = N3.frac (26540424260792686684005079797616109380321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38517847803750000 : Int) * (38517847803750000 : Int) * (1137809946184765950111496062916321 : Int) = (1483624599432848698514062500000000 : Int) * 33731438543067889 * 33731438543067889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G009082Y * q11EdgeS005G009082Y) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G009082Y ^ 2) = (q11EdgeS005G009082Y * q11EdgeS005G009082Y) := pow_two q11EdgeS005G009082Y
  have hBridge16 : (q11EdgeS005G009082Y ^ 2) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := hBridge15.trans hBridge14
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((26540424260792686684005079797616109380321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (63631039246613904146856642297616109380321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082E2U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (63631039246613904146856642297616109380321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082E2LogArgument = N3.frac (63631039246613904146856642297616109380321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63631039246613904146856642297616109380321 : Int) * 28445248654619148752787401572908025000000 = (63631039246613904146856642297616109380321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082E2U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082E2AtanArgument_exact : q11EdgeS005G009082E2U / q11EdgeS005G009082Y = q11EdgeS005G009082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G009082E2U = N3.frac (-162912320776522874639) (168657192715339445000) := by simp only [q11EdgeS005G009082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-162912320776522874639 : Int) * 33731438543067889 * (192589239018750000000 : Int) = (-162912320776522874639 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E2U / q11EdgeS005G009082Y) = N3.frac (-162912320776522874639) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082E2AtanArgument = N3.frac (-162912320776522874639) (192589239018750000000) := by simp only [q11EdgeS005G009082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-162912320776522874639 : Int) * 192589239018750000000 = (-162912320776522874639 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082E2U / q11EdgeS005G009082Y) = q11EdgeS005G009082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082E2LogK : Int := 1
def q11EdgeS005G009082E2LogDown : Rat := ((1229784776863 : Rat) / 1099511627776)
def q11EdgeS005G009082E2LogUp : Rat := ((38430774277 : Rat) / 34359738368)
def q11EdgeS005G009082E2LogY : Rat := ((130273149087 : Rat) / 2329296404639)
theorem q11EdgeS005G009082E2LogK_exact : logRed q11EdgeS005G009082E2LogArgument = q11EdgeS005G009082E2LogK := by
  have hBridge1 : q11EdgeS005G009082E2LogArgument = N3.frac (63631039246613904146856642297616109380321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-5171980117555467542174852138046978285919 : Int) * 63631039246613904146856642297616109380321 + (11569540974620284011347341803054019849034 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082E2LogArgument.num = (63631039246613904146856642297616109380321 : Int) ∧ q11EdgeS005G009082E2LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (-5171980117555467542174852138046978285919) (11569540974620284011347341803054019849034) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 63631039246613904146856642297616109380321 := by decide +kernel
  have hInt6 : (63631039246613904146856642297616109380321 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 63631039246613904146856642297616109380321 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 28445248654619148752787401572908025000000 := by decide +kernel
  have hInt9 : (28445248654619148752787401572908025000000 : Nat) < 2 ^ (134 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 28445248654619148752787401572908025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63631039246613904146856642297616109380321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (63631039246613904146856642297616109380321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082E2LogArgument / pow2z (1 : Int)) = N3.frac (63631039246613904146856642297616109380321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (56890497309238297505574803145816050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (63631039246613904146856642297616109380321 : Int) * 3 ≤ (4 : Int) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082E2LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (56890497309238297505574803145816050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 56890497309238297505574803145816050000000 ≤ (63631039246613904146856642297616109380321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 63631039246613904146856642297616109380321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082E2LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G009082E2LogDown_exact : rdn (q11EdgeS005G009082E2LogArgument / pow2z q11EdgeS005G009082E2LogK) = q11EdgeS005G009082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G009082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E2LogArgument = N3.frac (63631039246613904146856642297616109380321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63631039246613904146856642297616109380321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (63631039246613904146856642297616109380321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E2LogArgument / pow2z q11EdgeS005G009082E2LogK) = N3.frac (63631039246613904146856642297616109380321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : (1229784776863 : Int) * 56890497309238297505574803145816050000000 ≤ (63631039246613904146856642297616109380321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (63631039246613904146856642297616109380321 : Int) * 1099511627776 < ((1229784776863 : Int)+1) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082E2LogArgument / pow2z q11EdgeS005G009082E2LogK)) = N3.frac (1229784776863) 1099511627776 := root129_rdn_cert (1229784776863 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082E2LogDown = N3.frac (1229784776863) (1099511627776) := by simp only [q11EdgeS005G009082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1229784776863 : Int) * 1099511627776 = (1229784776863 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082E2LogArgument / pow2z q11EdgeS005G009082E2LogK)) = q11EdgeS005G009082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082E2LogUp_exact : rup (q11EdgeS005G009082E2LogArgument / pow2z q11EdgeS005G009082E2LogK) = q11EdgeS005G009082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G009082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E2LogArgument = N3.frac (63631039246613904146856642297616109380321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (63631039246613904146856642297616109380321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (63631039246613904146856642297616109380321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E2LogArgument / pow2z q11EdgeS005G009082E2LogK) = N3.frac (63631039246613904146856642297616109380321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : ((1229784776864 : Int)-1) * 56890497309238297505574803145816050000000 < (63631039246613904146856642297616109380321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (63631039246613904146856642297616109380321 : Int) * 1099511627776 ≤ (1229784776864 : Int) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082E2LogArgument / pow2z q11EdgeS005G009082E2LogK)) = N3.frac (1229784776864) 1099511627776 := root129_rup_cert (1229784776864 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082E2LogUp = N3.frac (38430774277) (34359738368) := by simp only [q11EdgeS005G009082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1229784776864 : Int) * 34359738368 = (38430774277 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082E2LogArgument / pow2z q11EdgeS005G009082E2LogK)) = q11EdgeS005G009082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082E2LogY_exact : logCoordinate q11EdgeS005G009082E2LogDown = q11EdgeS005G009082E2LogY := by
  have hBridge1 : q11EdgeS005G009082E2LogDown = N3.frac (1229784776863) (1099511627776) := by simp only [q11EdgeS005G009082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1229784776863 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (130273149087 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082E2LogDown - (1 : Rat)) = N3.frac (130273149087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1229784776863 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2329296404639 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082E2LogDown + (1 : Rat)) = N3.frac (2329296404639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (130273149087 : Int) * 1099511627776 * (2329296404639 : Int) = (130273149087 : Int) * 1099511627776 * (2329296404639 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082E2LogDown - (1 : Rat)) / (q11EdgeS005G009082E2LogDown + (1 : Rat))) = N3.frac (130273149087) (2329296404639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082E2LogDown = ((q11EdgeS005G009082E2LogDown - (1 : Rat)) / (q11EdgeS005G009082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082E2LogDown = N3.frac (130273149087) (2329296404639) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (130273149087 : Int) * 2329296404639 = (130273149087 : Int) * 2329296404639 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082E2LogDown = q11EdgeS005G009082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082E2LogH0 : Rat := ((1812014737172782514642567186973475570699335123214349857882797869045925931496195403659011928246866118996589397209548317876549132 : Rat) / 1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385)
def q11EdgeS005G009082E2LogH1 : Rat := ((334252689334469673203844897116779342992687805857254807336286286758397046419585868290077530661092227489 : Rat) / 1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555)
def q11EdgeS005G009082E2LogH2 : Rat := ((12325679360174192941811561812821060499529524181412240154214340330613314354272 : Rat) / 61490676002729623448340577848554939357949307506645116862348087134400729921985)
def q11EdgeS005G009082E2LogH3 : Rat := ((324600884843617669851322633812248870146604317582775 : Rat) / 2266677588003114433060831812345589177097189080414157)
def q11EdgeS005G009082E2LogH4 : Rat := ((59834578987663285788325652 : Rat) / 537136552325753030051311779)
def q11EdgeS005G009082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082E2LogP1 : Rat := ((16971093373043728933569 : Rat) / 5425621740664172020720321)
def q11EdgeS005G009082E2LogP2 : Rat := ((288018010276568772758404338496105082015077761 : Rat) / 29437371272767719909880932627864794507755702343041)
def q11EdgeS005G009082E2LogP3 : Rat := ((4887980545521916916976958434286909863902245244283458485067138259009 : Rat) / 159716041565531489476209293113129712618050149367909394447657369180261636161)
def q11EdgeS005G009082E2LogP4 : Rat := ((82954374243673675192525942763119054675596332718404640542840747100641467714790142876773121 : Rat) / 866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681)
def q11EdgeS005G009082E2LogP5 : Rat := ((1407826430991799702554991097118755147851435116465567301127954863424024583911978727960714185824261563361293798849 : Rat) / 4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601)
def q11EdgeS005G009082E2LogP6 : Rat := ((23892353813400736497851903348362886048966418164752644586147366778285506662009164244319556107327551154053177849764965028552759569662081 : Rat) / 25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921)
theorem q11EdgeS005G009082E2LogH6_exact : hsum (q11EdgeS005G009082E2LogY ^ 2) 6 0 = q11EdgeS005G009082E2LogH6 := by
  have hBridge1 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge8 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082E2LogH5_exact : hsum (q11EdgeS005G009082E2LogY ^ 2) 5 1 = q11EdgeS005G009082E2LogH5 := by
  have hBridge1 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge8 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16971093373043728933569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5425621740664172020720321 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH6)) = q11EdgeS005G009082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 5 0 q11EdgeS005G009082E2LogH6 q11EdgeS005G009082E2LogH5 q11EdgeS005G009082E2LogH6_exact hBridge32
theorem q11EdgeS005G009082E2LogH4_exact : hsum (q11EdgeS005G009082E2LogY ^ 2) 4 2 = q11EdgeS005G009082E2LogH4 := by
  have hBridge1 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge8 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E2LogH4 = N3.frac (59834578987663285788325652) (537136552325753030051311779) := by simp only [q11EdgeS005G009082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (59681839147305892227923531 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16971093373043728933569 : Int) * (1 : Int) * (59681839147305892227923531 : Int) = (16971093373043728933569 : Int) * 5425621740664172020720321 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH5) = N3.frac (16971093373043728933569) (59681839147305892227923531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (59681839147305892227923531 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (537136552325753030051311779 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 59681839147305892227923531 + (16971093373043728933569 : Int) * 9) * (537136552325753030051311779 : Int) = (59834578987663285788325652 : Int) * 9 * 59681839147305892227923531 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH5)) = N3.frac (59834578987663285788325652) (537136552325753030051311779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (537136552325753030051311779 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (537136552325753030051311779 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59834578987663285788325652 : Int) * 537136552325753030051311779 = (59834578987663285788325652 : Int) * 537136552325753030051311779 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH5)) = q11EdgeS005G009082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 4 1 q11EdgeS005G009082E2LogH5 q11EdgeS005G009082E2LogH4 q11EdgeS005G009082E2LogH5_exact hBridge32
theorem q11EdgeS005G009082E2LogH3_exact : hsum (q11EdgeS005G009082E2LogY ^ 2) 3 3 = q11EdgeS005G009082E2LogH3 := by
  have hBridge1 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge8 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E2LogH3 = N3.frac (324600884843617669851322633812248870146604317582775) (2266677588003114433060831812345589177097189080414157) := by simp only [q11EdgeS005G009082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E2LogH4 = N3.frac (59834578987663285788325652) (537136552325753030051311779) := by simp only [q11EdgeS005G009082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (537136552325753030051311779 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (323811084000444919008690258906512739585312725773451 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16971093373043728933569 : Int) * (59834578987663285788325652 : Int) * (323811084000444919008690258906512739585312725773451 : Int) = (112828691881821548947482129390875794470227401332 : Int) * 5425621740664172020720321 * 537136552325753030051311779 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH4) = N3.frac (112828691881821548947482129390875794470227401332) (323811084000444919008690258906512739585312725773451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (323811084000444919008690258906512739585312725773451 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2266677588003114433060831812345589177097189080414157 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 323811084000444919008690258906512739585312725773451 + (112828691881821548947482129390875794470227401332 : Int) * 7) * (2266677588003114433060831812345589177097189080414157 : Int) = (324600884843617669851322633812248870146604317582775 : Int) * 7 * 323811084000444919008690258906512739585312725773451 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH4)) = N3.frac (324600884843617669851322633812248870146604317582775) (2266677588003114433060831812345589177097189080414157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2266677588003114433060831812345589177097189080414157 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2266677588003114433060831812345589177097189080414157 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (324600884843617669851322633812248870146604317582775 : Int) * 2266677588003114433060831812345589177097189080414157 = (324600884843617669851322633812248870146604317582775 : Int) * 2266677588003114433060831812345589177097189080414157 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH4)) = q11EdgeS005G009082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 3 2 q11EdgeS005G009082E2LogH4 q11EdgeS005G009082E2LogH3 q11EdgeS005G009082E2LogH4_exact hBridge32
theorem q11EdgeS005G009082E2LogH2_exact : hsum (q11EdgeS005G009082E2LogY ^ 2) 2 4 = q11EdgeS005G009082E2LogH2 := by
  have hBridge1 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge8 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E2LogH2 = N3.frac (12325679360174192941811561812821060499529524181412240154214340330613314354272) (61490676002729623448340577848554939357949307506645116862348087134400729921985) := by simp only [q11EdgeS005G009082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E2LogH3 = N3.frac (324600884843617669851322633812248870146604317582775) (2266677588003114433060831812345589177097189080414157) := by simp only [q11EdgeS005G009082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2266677588003114433060831812345589177097189080414157 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12298135200545924689668115569710987871589861501329023372469617426880145984397 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16971093373043728933569 : Int) * (324600884843617669851322633812248870146604317582775 : Int) * (12298135200545924689668115569710987871589861501329023372469617426880145984397 : Int) = (5508831925653650428689248622014525587932536016643356348944580746633673975 : Int) * 5425621740664172020720321 * 2266677588003114433060831812345589177097189080414157 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH3) = N3.frac (5508831925653650428689248622014525587932536016643356348944580746633673975) (12298135200545924689668115569710987871589861501329023372469617426880145984397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12298135200545924689668115569710987871589861501329023372469617426880145984397 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61490676002729623448340577848554939357949307506645116862348087134400729921985 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 12298135200545924689668115569710987871589861501329023372469617426880145984397 + (5508831925653650428689248622014525587932536016643356348944580746633673975 : Int) * 5) * (61490676002729623448340577848554939357949307506645116862348087134400729921985 : Int) = (12325679360174192941811561812821060499529524181412240154214340330613314354272 : Int) * 5 * 12298135200545924689668115569710987871589861501329023372469617426880145984397 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH3)) = N3.frac (12325679360174192941811561812821060499529524181412240154214340330613314354272) (61490676002729623448340577848554939357949307506645116862348087134400729921985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61490676002729623448340577848554939357949307506645116862348087134400729921985 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61490676002729623448340577848554939357949307506645116862348087134400729921985 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (12325679360174192941811561812821060499529524181412240154214340330613314354272 : Int) * 61490676002729623448340577848554939357949307506645116862348087134400729921985 = (12325679360174192941811561812821060499529524181412240154214340330613314354272 : Int) * 61490676002729623448340577848554939357949307506645116862348087134400729921985 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH3)) = q11EdgeS005G009082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 2 3 q11EdgeS005G009082E2LogH3 q11EdgeS005G009082E2LogH2 q11EdgeS005G009082E2LogH3_exact hBridge32
theorem q11EdgeS005G009082E2LogH1_exact : hsum (q11EdgeS005G009082E2LogY ^ 2) 1 5 = q11EdgeS005G009082E2LogH1 := by
  have hBridge1 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge8 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E2LogH1 = N3.frac (334252689334469673203844897116779342992687805857254807336286286758397046419585868290077530661092227489) (1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555) := by simp only [q11EdgeS005G009082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E2LogH2 = N3.frac (12325679360174192941811561812821060499529524181412240154214340330613314354272) (61490676002729623448340577848554939357949307506645116862348087134400729921985) := by simp only [q11EdgeS005G009082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61490676002729623448340577848554939357949307506645116862348087134400729921985 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (333625148568546530859521890847768038894445526156794577610743422825914810335184700708397888037834157185 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16971093373043728933569 : Int) * (12325679360174192941811561812821060499529524181412240154214340330613314354272 : Int) * (333625148568546530859521890847768038894445526156794577610743422825914810335184700708397888037834157185 : Int) = (209180255307714114774335423003768032747426566820076575180954644160745361467055860559880874419356768 : Int) * 5425621740664172020720321 * 61490676002729623448340577848554939357949307506645116862348087134400729921985 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH2) = N3.frac (209180255307714114774335423003768032747426566820076575180954644160745361467055860559880874419356768) (333625148568546530859521890847768038894445526156794577610743422825914810335184700708397888037834157185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (333625148568546530859521890847768038894445526156794577610743422825914810335184700708397888037834157185 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 333625148568546530859521890847768038894445526156794577610743422825914810335184700708397888037834157185 + (209180255307714114774335423003768032747426566820076575180954644160745361467055860559880874419356768 : Int) * 3) * (1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555 : Int) = (334252689334469673203844897116779342992687805857254807336286286758397046419585868290077530661092227489 : Int) * 3 * 333625148568546530859521890847768038894445526156794577610743422825914810335184700708397888037834157185 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH2)) = N3.frac (334252689334469673203844897116779342992687805857254807336286286758397046419585868290077530661092227489) (1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (334252689334469673203844897116779342992687805857254807336286286758397046419585868290077530661092227489 : Int) * 1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555 = (334252689334469673203844897116779342992687805857254807336286286758397046419585868290077530661092227489 : Int) * 1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH2)) = q11EdgeS005G009082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 1 4 q11EdgeS005G009082E2LogH2 q11EdgeS005G009082E2LogH1 q11EdgeS005G009082E2LogH2_exact hBridge32
theorem q11EdgeS005G009082E2LogH0_exact : hsum (q11EdgeS005G009082E2LogY ^ 2) 0 6 = q11EdgeS005G009082E2LogH0 := by
  have hBridge1 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge8 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E2LogH0 = N3.frac (1812014737172782514642567186973475570699335123214349857882797869045925931496195403659011928246866118996589397209548317876549132) (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385) := by simp only [q11EdgeS005G009082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E2LogH1 = N3.frac (334252689334469673203844897116779342992687805857254807336286286758397046419585868290077530661092227489) (1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555) := by simp only [q11EdgeS005G009082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (16971093373043728933569 : Int) * (334252689334469673203844897116779342992687805857254807336286286758397046419585868290077530661092227489 : Int) * (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 : Int) = (1890877866962087521675471476913272262622632430988975451824109416067641374490343578512664500664538198280171597688616238892747 : Int) * 5425621740664172020720321 * 1000875445705639592578565672543304116683336578470383732832230268477744431005554102125193664113502471555 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH1) = N3.frac (1890877866962087521675471476913272262622632430988975451824109416067641374490343578512664500664538198280171597688616238892747) (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 + (1890877866962087521675471476913272262622632430988975451824109416067641374490343578512664500664538198280171597688616238892747 : Int) * 1) * (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 : Int) = (1812014737172782514642567186973475570699335123214349857882797869045925931496195403659011928246866118996589397209548317876549132 : Int) * 1 * 1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH1)) = N3.frac (1812014737172782514642567186973475570699335123214349857882797869045925931496195403659011928246866118996589397209548317876549132) (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1812014737172782514642567186973475570699335123214349857882797869045925931496195403659011928246866118996589397209548317876549132 : Int) * 1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 = (1812014737172782514642567186973475570699335123214349857882797869045925931496195403659011928246866118996589397209548317876549132 : Int) * 1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082E2LogY ^ 2) * q11EdgeS005G009082E2LogH1)) = q11EdgeS005G009082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 0 5 q11EdgeS005G009082E2LogH1 q11EdgeS005G009082E2LogH0 q11EdgeS005G009082E2LogH1_exact hBridge32
theorem q11EdgeS005G009082E2LogP0_exact : (q11EdgeS005G009082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082E2LogP0 := by
  have hBridge1 : q11EdgeS005G009082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082E2LogP1_exact : (q11EdgeS005G009082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082E2LogP1 := by
  have hBridge1 : q11EdgeS005G009082E2LogP1 = N3.frac (16971093373043728933569) (5425621740664172020720321) := by simp only [q11EdgeS005G009082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge10 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (16971093373043728933569 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 1 * 5425621740664172020720321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E2LogP0 * (q11EdgeS005G009082E2LogY ^ 2)) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16971093373043728933569 : Int) * 5425621740664172020720321 = (16971093373043728933569 : Int) * 5425621740664172020720321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E2LogP0 * (q11EdgeS005G009082E2LogY ^ 2)) = q11EdgeS005G009082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 0 q11EdgeS005G009082E2LogP0 q11EdgeS005G009082E2LogP1 q11EdgeS005G009082E2LogP0_exact hBridge19
theorem q11EdgeS005G009082E2LogP2_exact : (q11EdgeS005G009082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082E2LogP2 := by
  have hBridge1 : q11EdgeS005G009082E2LogP2 = N3.frac (288018010276568772758404338496105082015077761) (29437371272767719909880932627864794507755702343041) := by simp only [q11EdgeS005G009082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E2LogP1 = N3.frac (16971093373043728933569) (5425621740664172020720321) := by simp only [q11EdgeS005G009082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge10 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge9.trans hBridge8
  have hInt11 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (29437371272767719909880932627864794507755702343041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (16971093373043728933569 : Int) * (16971093373043728933569 : Int) * (29437371272767719909880932627864794507755702343041 : Int) = (288018010276568772758404338496105082015077761 : Int) * 5425621740664172020720321 * 5425621740664172020720321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E2LogP1 * (q11EdgeS005G009082E2LogY ^ 2)) = N3.frac (288018010276568772758404338496105082015077761) (29437371272767719909880932627864794507755702343041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29437371272767719909880932627864794507755702343041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (29437371272767719909880932627864794507755702343041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (288018010276568772758404338496105082015077761 : Int) * 29437371272767719909880932627864794507755702343041 = (288018010276568772758404338496105082015077761 : Int) * 29437371272767719909880932627864794507755702343041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E2LogP1 * (q11EdgeS005G009082E2LogY ^ 2)) = q11EdgeS005G009082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 1 q11EdgeS005G009082E2LogP1 q11EdgeS005G009082E2LogP2 q11EdgeS005G009082E2LogP1_exact hBridge19
theorem q11EdgeS005G009082E2LogP3_exact : (q11EdgeS005G009082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082E2LogP3 := by
  have hBridge1 : q11EdgeS005G009082E2LogP3 = N3.frac (4887980545521916916976958434286909863902245244283458485067138259009) (159716041565531489476209293113129712618050149367909394447657369180261636161) := by simp only [q11EdgeS005G009082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E2LogP2 = N3.frac (288018010276568772758404338496105082015077761) (29437371272767719909880932627864794507755702343041) := by simp only [q11EdgeS005G009082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge10 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge9.trans hBridge8
  have hInt11 : (29437371272767719909880932627864794507755702343041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (159716041565531489476209293113129712618050149367909394447657369180261636161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (288018010276568772758404338496105082015077761 : Int) * (16971093373043728933569 : Int) * (159716041565531489476209293113129712618050149367909394447657369180261636161 : Int) = (4887980545521916916976958434286909863902245244283458485067138259009 : Int) * 29437371272767719909880932627864794507755702343041 * 5425621740664172020720321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E2LogP2 * (q11EdgeS005G009082E2LogY ^ 2)) = N3.frac (4887980545521916916976958434286909863902245244283458485067138259009) (159716041565531489476209293113129712618050149367909394447657369180261636161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159716041565531489476209293113129712618050149367909394447657369180261636161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (159716041565531489476209293113129712618050149367909394447657369180261636161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4887980545521916916976958434286909863902245244283458485067138259009 : Int) * 159716041565531489476209293113129712618050149367909394447657369180261636161 = (4887980545521916916976958434286909863902245244283458485067138259009 : Int) * 159716041565531489476209293113129712618050149367909394447657369180261636161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E2LogP2 * (q11EdgeS005G009082E2LogY ^ 2)) = q11EdgeS005G009082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 2 q11EdgeS005G009082E2LogP2 q11EdgeS005G009082E2LogP3 q11EdgeS005G009082E2LogP2_exact hBridge19
theorem q11EdgeS005G009082E2LogP4_exact : (q11EdgeS005G009082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082E2LogP4 := by
  have hBridge1 : q11EdgeS005G009082E2LogP4 = N3.frac (82954374243673675192525942763119054675596332718404640542840747100641467714790142876773121) (866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681) := by simp only [q11EdgeS005G009082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E2LogP3 = N3.frac (4887980545521916916976958434286909863902245244283458485067138259009) (159716041565531489476209293113129712618050149367909394447657369180261636161) := by simp only [q11EdgeS005G009082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge10 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge9.trans hBridge8
  have hInt11 : (159716041565531489476209293113129712618050149367909394447657369180261636161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4887980545521916916976958434286909863902245244283458485067138259009 : Int) * (16971093373043728933569 : Int) * (866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681 : Int) = (82954374243673675192525942763119054675596332718404640542840747100641467714790142876773121 : Int) * 159716041565531489476209293113129712618050149367909394447657369180261636161 * 5425621740664172020720321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E2LogP3 * (q11EdgeS005G009082E2LogY ^ 2)) = N3.frac (82954374243673675192525942763119054675596332718404640542840747100641467714790142876773121) (866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82954374243673675192525942763119054675596332718404640542840747100641467714790142876773121 : Int) * 866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681 = (82954374243673675192525942763119054675596332718404640542840747100641467714790142876773121 : Int) * 866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E2LogP3 * (q11EdgeS005G009082E2LogY ^ 2)) = q11EdgeS005G009082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 3 q11EdgeS005G009082E2LogP3 q11EdgeS005G009082E2LogP4 q11EdgeS005G009082E2LogP3_exact hBridge19
theorem q11EdgeS005G009082E2LogP5_exact : (q11EdgeS005G009082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082E2LogP5 := by
  have hBridge1 : q11EdgeS005G009082E2LogP5 = N3.frac (1407826430991799702554991097118755147851435116465567301127954863424024583911978727960714185824261563361293798849) (4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601) := by simp only [q11EdgeS005G009082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E2LogP4 = N3.frac (82954374243673675192525942763119054675596332718404640542840747100641467714790142876773121) (866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681) := by simp only [q11EdgeS005G009082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge10 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge9.trans hBridge8
  have hInt11 : (866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82954374243673675192525942763119054675596332718404640542840747100641467714790142876773121 : Int) * (16971093373043728933569 : Int) * (4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601 : Int) = (1407826430991799702554991097118755147851435116465567301127954863424024583911978727960714185824261563361293798849 : Int) * 866558827450770210024732184020176724401157210796869032755177721625752754117362858982851657241127681 * 5425621740664172020720321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E2LogP4 * (q11EdgeS005G009082E2LogY ^ 2)) = N3.frac (1407826430991799702554991097118755147851435116465567301127954863424024583911978727960714185824261563361293798849) (4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1407826430991799702554991097118755147851435116465567301127954863424024583911978727960714185824261563361293798849 : Int) * 4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601 = (1407826430991799702554991097118755147851435116465567301127954863424024583911978727960714185824261563361293798849 : Int) * 4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E2LogP4 * (q11EdgeS005G009082E2LogY ^ 2)) = q11EdgeS005G009082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 4 q11EdgeS005G009082E2LogP4 q11EdgeS005G009082E2LogP5 q11EdgeS005G009082E2LogP4_exact hBridge19
theorem q11EdgeS005G009082E2LogP6_exact : (q11EdgeS005G009082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082E2LogP6 := by
  have hBridge1 : q11EdgeS005G009082E2LogP6 = N3.frac (23892353813400736497851903348362886048966418164752644586147366778285506662009164244319556107327551154053177849764965028552759569662081) (25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921) := by simp only [q11EdgeS005G009082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E2LogP5 = N3.frac (1407826430991799702554991097118755147851435116465567301127954863424024583911978727960714185824261563361293798849) (4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601) := by simp only [q11EdgeS005G009082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge10 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge9.trans hBridge8
  have hInt11 : (4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1407826430991799702554991097118755147851435116465567301127954863424024583911978727960714185824261563361293798849 : Int) * (16971093373043728933569 : Int) * (25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921 : Int) = (23892353813400736497851903348362886048966418164752644586147366778285506662009164244319556107327551154053177849764965028552759569662081 : Int) * 4701620413781351758755562897393668307627824651385352941379152622415216337978454701507790295444679430644959027563271952305601 * 5425621740664172020720321 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E2LogP5 * (q11EdgeS005G009082E2LogY ^ 2)) = N3.frac (23892353813400736497851903348362886048966418164752644586147366778285506662009164244319556107327551154053177849764965028552759569662081) (25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23892353813400736497851903348362886048966418164752644586147366778285506662009164244319556107327551154053177849764965028552759569662081 : Int) * 25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921 = (23892353813400736497851903348362886048966418164752644586147366778285506662009164244319556107327551154053177849764965028552759569662081 : Int) * 25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E2LogP5 * (q11EdgeS005G009082E2LogY ^ 2)) = q11EdgeS005G009082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2LogY ^ 2) 5 q11EdgeS005G009082E2LogP5 q11EdgeS005G009082E2LogP6 q11EdgeS005G009082E2LogP5_exact hBridge19
def q11EdgeS005G009082E2LogPositive : QI := ⟨((885239076637 : Rat) / 1099511627776), ((885239076639 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082E2LogPositive_exact : logPos q11EdgeS005G009082E2LogArgument q11EdgeS005G009082E2LogK = q11EdgeS005G009082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082E2LogArgument q11EdgeS005G009082E2LogK q11EdgeS005G009082E2LogDown q11EdgeS005G009082E2LogUp q11EdgeS005G009082E2LogY q11EdgeS005G009082E2LogH0 q11EdgeS005G009082E2LogP6 q11EdgeS005G009082E2LogPositive
    q11EdgeS005G009082E2LogDown_exact q11EdgeS005G009082E2LogUp_exact q11EdgeS005G009082E2LogY_exact q11EdgeS005G009082E2LogH0_exact q11EdgeS005G009082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E2LogDown = N3.frac (1229784776863) (1099511627776) := by simp only [q11EdgeS005G009082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082E2LogUp = N3.frac (38430774277) (34359738368) := by simp only [q11EdgeS005G009082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082E2LogY = N3.frac (130273149087) (2329296404639) := by simp only [q11EdgeS005G009082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082E2LogH0 = N3.frac (1812014737172782514642567186973475570699335123214349857882797869045925931496195403659011928246866118996589397209548317876549132) (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385) := by simp only [q11EdgeS005G009082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082E2LogP6 = N3.frac (23892353813400736497851903348362886048966418164752644586147366778285506662009164244319556107327551154053177849764965028552759569662081) (25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921) := by simp only [q11EdgeS005G009082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1229784776863 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2329296404639 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2329296404639 ≤ (130273149087 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G009082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (130273149087 : Int) * (1812014737172782514642567186973475570699335123214349857882797869045925931496195403659011928246866118996589397209548317876549132 : Int) * (4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015 : Int) = (236056866003551017408657915665009787336266893358278513693742988966905811323763212794154606239615336460571773387202949794661752334116442484 : Int) * 2329296404639 * 1810123859305820427120891715496562298436712490783360882430973759629858290121705060080499263746201580798309225611859701637656385 := by decide +kernel
  have hBridge21 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0) = N3.frac (236056866003551017408657915665009787336266893358278513693742988966905811323763212794154606239615336460571773387202949794661752334116442484) (4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (236056866003551017408657915665009787336266893358278513693742988966905811323763212794154606239615336460571773387202949794661752334116442484 : Int) * (4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015 : Int) = (472113732007102034817315831330019574672533786716557027387485977933811622647526425588309212479230672921143546774405899589323504668232884968 : Int) * 1 * 4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0)) = N3.frac (472113732007102034817315831330019574672533786716557027387485977933811622647526425588309212479230672921143546774405899589323504668232884968) (4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (59418520300148546608534296680061340512752384165900831751287206987511900066072703831995185571083648560861795124881419695352752902789748914110273023824846716735519 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (130273149087 : Int) * (23892353813400736497851903348362886048966418164752644586147366778285506662009164244319556107327551154053177849764965028552759569662081 : Int) * (59418520300148546608534296680061340512752384165900831751287206987511900066072703831995185571083648560861795124881419695352752902789748914110273023824846716735519 : Int) = (3112532170372507124260263260147992751634594575833206196648699327260058683631251572560511225639543444634588542348557377073994859263854240323670047 : Int) * 2329296404639 * 25509213933362582439772489556055108084232104494364950292254863993153291269344075590168781829693580281544794470465466802277053451431298289440742817921 := by decide +kernel
  have hBridge31 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) = N3.frac (3112532170372507124260263260147992751634594575833206196648699327260058683631251572560511225639543444634588542348557377073994859263854240323670047) (59418520300148546608534296680061340512752384165900831751287206987511900066072703831995185571083648560861795124881419695352752902789748914110273023824846716735519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2329296404639 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (130273149087 : Int) * (130273149087 : Int) * (5425621740664172020720321 : Int) = (16971093373043728933569 : Int) * 2329296404639 * 2329296404639 := by decide +kernel
  have hBridge36 : (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) = N3.frac (16971093373043728933569) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G009082E2LogY ^ 2) = (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogY) := pow_two q11EdgeS005G009082E2LogY
  have hBridge38 : (q11EdgeS005G009082E2LogY ^ 2) = N3.frac (16971093373043728933569) (5425621740664172020720321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5425621740664172020720321 - (16971093373043728933569 : Int) * 1) * (5425621740664172020720321 : Int) = (5408650647291128291786752 : Int) * 1 * 5425621740664172020720321 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2)) = N3.frac (5408650647291128291786752) (5425621740664172020720321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (59418520300148546608534296680061340512752384165900831751287206987511900066072703831995185571083648560861795124881419695352752902789748914110273023824846716735519 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5425621740664172020720321 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (59232661922196368662502557224725584049698645516583816780534433902272392635206025483177338914959038956732053325200516586676732614035685793434464693502776944099328 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5408650647291128291786752 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (3112532170372507124260263260147992751634594575833206196648699327260058683631251572560511225639543444634588542348557377073994859263854240323670047 : Int) * 5425621740664172020720321 * (59232661922196368662502557224725584049698645516583816780534433902272392635206025483177338914959038956732053325200516586676732614035685793434464693502776944099328 : Int) = (3112532170372507124260263260147992751634594575833206196648699327260058683631251572560511225639543444634588542348557377073994859263854240323670047 : Int) * 59418520300148546608534296680061340512752384165900831751287206987511900066072703831995185571083648560861795124881419695352752902789748914110273023824846716735519 * (5408650647291128291786752 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2))) = N3.frac (3112532170372507124260263260147992751634594575833206196648699327260058683631251572560511225639543444634588542348557377073994859263854240323670047) (59232661922196368662502557224725584049698645516583816780534433902272392635206025483177338914959038956732053325200516586676732614035685793434464693502776944099328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (59232661922196368662502557224725584049698645516583816780534433902272392635206025483177338914959038956732053325200516586676732614035685793434464693502776944099328 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (29616330961098184331251278612362792024849322758291908390267216951136196317603012741588669457479519478366026662600258293338366307017842896717232346751388472049664 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (3112532170372507124260263260147992751634594575833206196648699327260058683631251572560511225639543444634588542348557377073994859263854240323670047 : Int) * (29616330961098184331251278612362792024849322758291908390267216951136196317603012741588669457479519478366026662600258293338366307017842896717232346751388472049664 : Int) = (3112532170372507124260263260147992751634594575833206196648699327260058683631251572560511225639543444634588542348557377073994859263854240323670047 : Int) * 1 * 59232661922196368662502557224725584049698645516583816780534433902272392635206025483177338914959038956732053325200516586676732614035685793434464693502776944099328 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2)))) = N3.frac (3112532170372507124260263260147992751634594575833206196648699327260058683631251572560511225639543444634588542348557377073994859263854240323670047) (29616330961098184331251278612362792024849322758291908390267216951136196317603012741588669457479519478366026662600258293338366307017842896717232346751388472049664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G009082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G009082E2LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G009082E2LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((38430774277 : Int) * 1099511627776 - (1229784776863 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G009082E2LogUp - q11EdgeS005G009082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1229784776863 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1229784776863 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1229784776863 : Int) = (1 : Int) * 1099511627776 * (1229784776863 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G009082E2LogUp - q11EdgeS005G009082E2LogDown) / q11EdgeS005G009082E2LogDown) = N3.frac (1) (1229784776863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (29616330961098184331251278612362792024849322758291908390267216951136196317603012741588669457479519478366026662600258293338366307017842896717232346751388472049664 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((472113732007102034817315831330019574672533786716557027387485977933811622647526425588309212479230672921143546774405899589323504668232884968 : Int) * 29616330961098184331251278612362792024849322758291908390267216951136196317603012741588669457479519478366026662600258293338366307017842896717232346751388472049664 - (3112532170372507124260263260147992751634594575833206196648699327260058683631251572560511225639543444634588542348557377073994859263854240323670047 : Int) * 4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015) * (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 : Int) = (1276749121107620148444108324619503378975750042700482309766607206620275099231837660695656503524095211278316215065792526070700439613289855363350374431854969588203873 : Int) * 4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015 * 29616330961098184331251278612362792024849322758291908390267216951136196317603012741588669457479519478366026662600258293338366307017842896717232346751388472049664 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2))))) = N3.frac (1276749121107620148444108324619503378975750042700482309766607206620275099231837660695656503524095211278316215065792526070700439613289855363350374431854969588203873) (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G009082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1276749121107620148444108324619503378975750042700482309766607206620275099231837660695656503524095211278316215065792526070700439613289855363350374431854969588203873 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640) * (1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000 : Int) = (875493287871413949227928253705711460866137036676774319851293156064792287017807729918103649684272607907350459350425449957993056269492421261453205473182897373092873821920237197713 : Int) * 11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2))))) + ((q11EdgeS005G009082E2LogK : Rat) * L2.lo)) = N3.frac (875493287871413949227928253705711460866137036676774319851293156064792287017807729918103649684272607907350459350425449957993056269492421261453205473182897373092873821920237197713) (1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (29616330961098184331251278612362792024849322758291908390267216951136196317603012741588669457479519478366026662600258293338366307017842896717232346751388472049664 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((472113732007102034817315831330019574672533786716557027387485977933811622647526425588309212479230672921143546774405899589323504668232884968 : Int) * 29616330961098184331251278612362792024849322758291908390267216951136196317603012741588669457479519478366026662600258293338366307017842896717232346751388472049664 + (3112532170372507124260263260147992751634594575833206196648699327260058683631251572560511225639543444634588542348557377073994859263854240323670047 : Int) * 4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015) * (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 : Int) = (1276749121107622545093879511449989059378460356654901068404430598189046518730319650940842899587806082871959957514244894703878048002470202339392007599620018814140063 : Int) * 4216314997432318603258856399109783442312912535064624928091301560397581518613555766181880418960113940346439938627849097943084277914601970015 * 29616330961098184331251278612362792024849322758291908390267216951136196317603012741588669457479519478366026662600258293338366307017842896717232346751388472049664 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2))))) = N3.frac (1276749121107622545093879511449989059378460356654901068404430598189046518730319650940842899587806082871959957514244894703878048002470202339392007599620018814140063) (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1229784776863 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1276749121107622545093879511449989059378460356654901068404430598189046518730319650940842899587806082871959957514244894703878048002470202339392007599620018814140063 : Int) * 1229784776863 + (1 : Int) * 11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640) * (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 : Int) = (1276749121116894319825965851225707043253807220474869714515975439053127666585158118207371789074154063255814788977782381780452695805600390035015682757160676800413343 : Int) * 11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 * 1229784776863 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2))))) + ((q11EdgeS005G009082E2LogUp - q11EdgeS005G009082E2LogDown) / q11EdgeS005G009082E2LogDown)) = N3.frac (1276749121116894319825965851225707043253807220474869714515975439053127666585158118207371789074154063255814788977782381780452695805600390035015682757160676800413343) (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G009082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1276749121116894319825965851225707043253807220474869714515975439053127666585158118207371789074154063255814788977782381780452695805600390035015682757160676800413343 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640) * (1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000 : Int) = (875493287872298403134298398933737513841370965361022965603144735892558224068014232454677319225854335114821373395103133855862469307499359634503950421904551952965539651912463279727 : Int) * 11402287420022800967531742265759674929566989261942384730252878526187435582277159905511637741129614999170920265101099442935271028201869515236134453499284561739120640 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2))))) + ((q11EdgeS005G009082E2LogUp - q11EdgeS005G009082E2LogDown) / q11EdgeS005G009082E2LogDown)) + ((q11EdgeS005G009082E2LogK : Rat) * L2.hi)) = N3.frac (875493287872298403134298398933737513841370965361022965603144735892558224068014232454677319225854335114821373395103133855862469307499359634503950421904551952965539651912463279727) (1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (885239076637 : Int) * 1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000 ≤ (875493287871413949227928253705711460866137036676774319851293156064792287017807729918103649684272607907350459350425449957993056269492421261453205473182897373092873821920237197713 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (875493287871413949227928253705711460866137036676774319851293156064792287017807729918103649684272607907350459350425449957993056269492421261453205473182897373092873821920237197713 : Int) * 1099511627776 < ((885239076637 : Int)+1) * 1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2))))) + ((q11EdgeS005G009082E2LogK : Rat) * L2.lo))) = N3.frac (885239076637) 1099511627776 := root129_rdn_cert (885239076637 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((885239076639 : Int)-1) * 1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000 < (875493287872298403134298398933737513841370965361022965603144735892558224068014232454677319225854335114821373395103133855862469307499359634503950421904551952965539651912463279727 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (875493287872298403134298398933737513841370965361022965603144735892558224068014232454677319225854335114821373395103133855862469307499359634503950421904551952965539651912463279727 : Int) * 1099511627776 ≤ (885239076639 : Int) * 1087406866075782868149923540664641850430201460069883797669685223215812261798587790061153196442567348401157404432401603978659727878748847507108159398964363264000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2))))) + ((q11EdgeS005G009082E2LogUp - q11EdgeS005G009082E2LogDown) / q11EdgeS005G009082E2LogDown)) + ((q11EdgeS005G009082E2LogK : Rat) * L2.hi))) = N3.frac (885239076639) 1099511627776 := root129_rup_cert (885239076639 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G009082E2LogPositive.lo = N3.frac (885239076637) (1099511627776) := by simp only [q11EdgeS005G009082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G009082E2LogPositive.hi = N3.frac (885239076639) (1099511627776) := by simp only [q11EdgeS005G009082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (885239076637 : Int) * 1099511627776 = (885239076637 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2))))) + ((q11EdgeS005G009082E2LogK : Rat) * L2.lo))) = q11EdgeS005G009082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (885239076639 : Int) * 1099511627776 = (885239076639 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082E2LogY * q11EdgeS005G009082E2LogP6) / ((1 : Rat) - (q11EdgeS005G009082E2LogY ^ 2))))) + ((q11EdgeS005G009082E2LogUp - q11EdgeS005G009082E2LogDown) / q11EdgeS005G009082E2LogDown)) + ((q11EdgeS005G009082E2LogK : Rat) * L2.hi))) = q11EdgeS005G009082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G009082E2LogValue : QI := ⟨((885239076637 : Rat) / 1099511627776), ((885239076639 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G009082E2LogValue_exact : logI q11EdgeS005G009082E2LogArgument = q11EdgeS005G009082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082E2LogArgument q11EdgeS005G009082E2LogK q11EdgeS005G009082E2LogPositive q11EdgeS005G009082E2LogValue q11EdgeS005G009082E2LogK_exact q11EdgeS005G009082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E2LogArgument = N3.frac (63631039246613904146856642297616109380321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (63631039246613904146856642297616109380321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082E2LogPositive.lo = N3.frac (885239076637) (1099511627776) := by simp only [q11EdgeS005G009082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082E2LogPositive.hi = N3.frac (885239076639) (1099511627776) := by simp only [q11EdgeS005G009082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082E2LogValue.lo = N3.frac (885239076637) (1099511627776) := by simp only [q11EdgeS005G009082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082E2LogValue.hi = N3.frac (885239076639) (1099511627776) := by simp only [q11EdgeS005G009082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (885239076637 : Int) * 1099511627776 = (885239076637 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082E2LogPositive.lo = q11EdgeS005G009082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (885239076639 : Int) * 1099511627776 = (885239076639 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082E2LogPositive.hi = q11EdgeS005G009082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082E2AtanMagnitude : Rat := ((162912320776522874639 : Rat) / 192589239018750000000)
def q11EdgeS005G009082E2AtanReduced : Rat := ((162912320776522874639 : Rat) / 192589239018750000000)
def q11EdgeS005G009082E2AtanRatio : Rat := ((73881566049841498556 : Rat) / 1259093918404568623917)
def q11EdgeS005G009082E2AtanDown : Rat := ((16129384743 : Rat) / 274877906944)
def q11EdgeS005G009082E2AtanUp : Rat := ((64517538973 : Rat) / 1099511627776)
def q11EdgeS005G009082E2AtanIndex : Nat := 3
theorem q11EdgeS005G009082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082E2AtanArgument = q11EdgeS005G009082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082E2AtanArgument = N3.frac (-162912320776522874639) (192589239018750000000) := by simp only [q11EdgeS005G009082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-162912320776522874639 : Int) * 1 < (0 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G009082E2AtanArgument) = N3.frac (162912320776522874639) (192589239018750000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-162912320776522874639) (192589239018750000000))
  have hBridge8 : q11EdgeS005G009082E2AtanMagnitude = N3.frac (162912320776522874639) (192589239018750000000) := by simp only [q11EdgeS005G009082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (162912320776522874639 : Int) * 192589239018750000000 = (162912320776522874639 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G009082E2AtanArgument) = q11EdgeS005G009082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G009082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082E2AtanMagnitude = q11EdgeS005G009082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G009082E2AtanMagnitude = N3.frac (162912320776522874639) (192589239018750000000) := by simp only [q11EdgeS005G009082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (162912320776522874639 : Int) * 1 ≤ (1 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082E2AtanReduced = N3.frac (162912320776522874639) (192589239018750000000) := by simp only [q11EdgeS005G009082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (162912320776522874639 : Int) * 192589239018750000000 = (162912320776522874639 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082E2AtanMagnitude = q11EdgeS005G009082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082E2AtanIndex_exact : atIdx q11EdgeS005G009082E2AtanReduced = q11EdgeS005G009082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G009082E2AtanReduced = N3.frac (162912320776522874639) (192589239018750000000) := by simp only [q11EdgeS005G009082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 192589239018750000000 ≤ (162912320776522874639 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 192589239018750000000 ≤ (162912320776522874639 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 192589239018750000000 ≤ (162912320776522874639 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G009082E2AtanIndex]
theorem q11EdgeS005G009082E2AtanRatio_exact : (q11EdgeS005G009082E2AtanReduced - (q11EdgeS005G009082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082E2AtanReduced * ((q11EdgeS005G009082E2AtanIndex : Rat) / 4)) = q11EdgeS005G009082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G009082E2AtanReduced = N3.frac (162912320776522874639) (192589239018750000000) := by simp only [q11EdgeS005G009082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G009082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G009082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G009082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((162912320776522874639 : Int) * 4 - (3 : Int) * 192589239018750000000) * (192589239018750000000 : Int) = (18470391512460374639 : Int) * 192589239018750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082E2AtanReduced - ((q11EdgeS005G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (18470391512460374639) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (162912320776522874639 : Int) * (3 : Int) * (256785652025000000000 : Int) = (162912320776522874639 : Int) * 192589239018750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082E2AtanReduced * ((q11EdgeS005G009082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (162912320776522874639) (256785652025000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 256785652025000000000 + (162912320776522874639 : Int) * 1) * (256785652025000000000 : Int) = (419697972801522874639 : Int) * 1 * 256785652025000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082E2AtanReduced * ((q11EdgeS005G009082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (419697972801522874639) (256785652025000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1259093918404568623917 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (419697972801522874639 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (18470391512460374639 : Int) * 256785652025000000000 * (1259093918404568623917 : Int) = (73881566049841498556 : Int) * 192589239018750000000 * (419697972801522874639 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082E2AtanReduced - ((q11EdgeS005G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082E2AtanReduced * ((q11EdgeS005G009082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73881566049841498556) (1259093918404568623917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082E2AtanRatio = N3.frac (73881566049841498556) (1259093918404568623917) := by simp only [q11EdgeS005G009082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1259093918404568623917 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1259093918404568623917 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (73881566049841498556 : Int) * 1259093918404568623917 = (73881566049841498556 : Int) * 1259093918404568623917 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082E2AtanReduced - ((q11EdgeS005G009082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082E2AtanReduced * ((q11EdgeS005G009082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082E2AtanDown_exact : rdn q11EdgeS005G009082E2AtanRatio = q11EdgeS005G009082E2AtanDown := by
  have hBridge1 : q11EdgeS005G009082E2AtanRatio = N3.frac (73881566049841498556) (1259093918404568623917) := by simp only [q11EdgeS005G009082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1259093918404568623917 : Nat) := by decide +kernel
  have hInt3 : (64517538972 : Int) * 1259093918404568623917 ≤ (73881566049841498556 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (73881566049841498556 : Int) * 1099511627776 < ((64517538972 : Int)+1) * 1259093918404568623917 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082E2AtanRatio) = N3.frac (64517538972) 1099511627776 := root129_rdn_cert (64517538972 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64517538972 : Int) * 274877906944 = (16129384743 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082E2AtanRatio) = q11EdgeS005G009082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082E2AtanUp_exact : rup q11EdgeS005G009082E2AtanRatio = q11EdgeS005G009082E2AtanUp := by
  have hBridge1 : q11EdgeS005G009082E2AtanRatio = N3.frac (73881566049841498556) (1259093918404568623917) := by simp only [q11EdgeS005G009082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1259093918404568623917 : Nat) := by decide +kernel
  have hInt3 : ((64517538973 : Int)-1) * 1259093918404568623917 < (73881566049841498556 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (73881566049841498556 : Int) * 1099511627776 ≤ (64517538973 : Int) * 1259093918404568623917 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082E2AtanRatio) = N3.frac (64517538973) 1099511627776 := root129_rup_cert (64517538973 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082E2AtanUp = N3.frac (64517538973) (1099511627776) := by simp only [q11EdgeS005G009082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (64517538973 : Int) * 1099511627776 = (64517538973 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082E2AtanRatio) = q11EdgeS005G009082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082E2AtanH0 : Rat := ((947024854099797887886724230778732596591791070992906211117061578609412910438282634918481417849590991966542382154145997 : Rat) / (385 * 2 ^ 380))
def q11EdgeS005G009082E2AtanH1 : Rat := ((12522282119348842213813931341963560817282497444973323139818114203996082361739900787654267038761 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS005G009082E2AtanH2 : Rat := ((33133184556704715024721012419857536818202521107898931479046693309028717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS005G009082E2AtanH3 : Rat := ((62631196455967830561363339374860937521099218471 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G009082E2AtanH4 : Rat := ((828795087515368067026055 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G009082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082E2AtanP1 : Rat := ((260157052187721176049 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G009082E2AtanP2 : Rat := ((67681691803004679553000935033219651250401 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G009082E2AtanP3 : Rat := ((17607869426547548956959402689025665689405075793514909102845649 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G009082E2AtanP4 : Rat := ((4580811405316910830936970199276612294025643141437628657352889479068268722802660801 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G009082E2AtanP5 : Rat := ((1191730391835139951788195477586809845361740080975538020441908346696245761887159785146997320910152355249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G009082E2AtanP6 : Rat := ((310037065742347910553267122922901739061985337718274931341871101128557674407745924551385866160055693034742625139109518231201 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G009082E2AtanH6_exact : hsum (-q11EdgeS005G009082E2AtanDown ^ 2) 6 0 = q11EdgeS005G009082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge8 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (-260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082E2AtanH5_exact : hsum (-q11EdgeS005G009082E2AtanDown ^ 2) 5 1 = q11EdgeS005G009082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge8 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (-260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-260157052187721176049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH6)) = q11EdgeS005G009082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E2AtanDown ^ 2) 5 0 q11EdgeS005G009082E2AtanH6 q11EdgeS005G009082E2AtanH5 q11EdgeS005G009082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0b363174adedb237 : q11EdgeS005G009082E2AtanH4 = N3.frac (828795087515368067026055) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanH4_exact : hsum (-q11EdgeS005G009082E2AtanDown ^ 2) 4 2 = q11EdgeS005G009082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge8 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (-260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E2AtanH4 = N3.frac (828795087515368067026055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0b363174adedb237
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-260157052187721176049 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-260157052187721176049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH5) = N3.frac (-260157052187721176049) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-260157052187721176049 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828795087515368067026055 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH5)) = N3.frac (828795087515368067026055) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828795087515368067026055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828795087515368067026055 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH5)) = q11EdgeS005G009082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E2AtanDown ^ 2) 4 1 q11EdgeS005G009082E2AtanH5 q11EdgeS005G009082E2AtanH4 q11EdgeS005G009082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c25044a13eda6a2 : q11EdgeS005G009082E2AtanH3 = N3.frac (62631196455967830561363339374860937521099218471) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanH3_exact : hsum (-q11EdgeS005G009082E2AtanDown ^ 2) 3 3 = q11EdgeS005G009082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge8 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (-260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E2AtanH3 = N3.frac (62631196455967830561363339374860937521099218471) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6c25044a13eda6a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E2AtanH4 = N3.frac (828795087515368067026055) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0b363174adedb237
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-260157052187721176049 : Int) * (828795087515368067026055 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-23957431870629172171606182988121211391661855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH4) = N3.frac (-23957431870629172171606182988121211391661855) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-23957431870629172171606182988121211391661855 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62631196455967830561363339374860937521099218471 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH4)) = N3.frac (62631196455967830561363339374860937521099218471) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62631196455967830561363339374860937521099218471 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62631196455967830561363339374860937521099218471 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH4)) = q11EdgeS005G009082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E2AtanDown ^ 2) 3 2 q11EdgeS005G009082E2AtanH4 q11EdgeS005G009082E2AtanH3 q11EdgeS005G009082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_986f26ec456fa755 : q11EdgeS005G009082E2AtanH2 = N3.frac (33133184556704715024721012419857536818202521107898931479046693309028717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanH2_exact : hsum (-q11EdgeS005G009082E2AtanDown ^ 2) 2 4 = q11EdgeS005G009082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge8 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (-260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E2AtanH2 = N3.frac (33133184556704715024721012419857536818202521107898931479046693309028717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_986f26ec456fa755
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E2AtanH3 = N3.frac (62631196455967830561363339374860937521099218471) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_6c25044a13eda6a2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-260157052187721176049 : Int) * (62631196455967830561363339374860937521099218471 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-16293947444974640461750033470129634343688164134210763534590903601079 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH3) = N3.frac (-16293947444974640461750033470129634343688164134210763534590903601079) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-16293947444974640461750033470129634343688164134210763534590903601079 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33133184556704715024721012419857536818202521107898931479046693309028717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH3)) = N3.frac (33133184556704715024721012419857536818202521107898931479046693309028717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33133184556704715024721012419857536818202521107898931479046693309028717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33133184556704715024721012419857536818202521107898931479046693309028717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH3)) = q11EdgeS005G009082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E2AtanDown ^ 2) 2 3 q11EdgeS005G009082E2AtanH3 q11EdgeS005G009082E2AtanH2 q11EdgeS005G009082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d31692339db30cf : q11EdgeS005G009082E2AtanH1 = N3.frac (12522282119348842213813931341963560817282497444973323139818114203996082361739900787654267038761) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanH1_exact : hsum (-q11EdgeS005G009082E2AtanDown ^ 2) 1 5 = q11EdgeS005G009082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge8 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (-260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E2AtanH1 = N3.frac (12522282119348842213813931341963560817282497444973323139818114203996082361739900787654267038761) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d31692339db30cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E2AtanH2 = N3.frac (33133184556704715024721012419857536818202521107898931479046693309028717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_986f26ec456fa755
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-260157052187721176049 : Int) * (33133184556704715024721012419857536818202521107898931479046693309028717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-8619831623864025866564699546069551598182620002948054700170321342302148267417774145153599133 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH2) = N3.frac (-8619831623864025866564699546069551598182620002948054700170321342302148267417774145153599133) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-8619831623864025866564699546069551598182620002948054700170321342302148267417774145153599133 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12522282119348842213813931341963560817282497444973323139818114203996082361739900787654267038761 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH2)) = N3.frac (12522282119348842213813931341963560817282497444973323139818114203996082361739900787654267038761) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12522282119348842213813931341963560817282497444973323139818114203996082361739900787654267038761 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12522282119348842213813931341963560817282497444973323139818114203996082361739900787654267038761 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH2)) = q11EdgeS005G009082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E2AtanDown ^ 2) 1 4 q11EdgeS005G009082E2AtanH2 q11EdgeS005G009082E2AtanH1 q11EdgeS005G009082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0f2bdff76cb54ace : q11EdgeS005G009082E2AtanH0 = N3.frac (947024854099797887886724230778732596591791070992906211117061578609412910438282634918481417849590991966542382154145997) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanH0_exact : hsum (-q11EdgeS005G009082E2AtanDown ^ 2) 0 6 = q11EdgeS005G009082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge8 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (-260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E2AtanH0 = N3.frac (947024854099797887886724230778732596591791070992906211117061578609412910438282634918481417849590991966542382154145997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0f2bdff76cb54ace
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E2AtanH1 = N3.frac (12522282119348842213813931341963560817282497444973323139818114203996082361739900787654267038761) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9d31692339db30cf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-260157052187721176049 : Int) * (12522282119348842213813931341963560817282497444973323139818114203996082361739900787654267038761 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1085920000944268158740171630973110592940155202668599330444231430249769688368995418674363908577290640367103862611763 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH1) = N3.frac (-1085920000944268158740171630973110592940155202668599330444231430249769688368995418674363908577290640367103862611763) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1085920000944268158740171630973110592940155202668599330444231430249769688368995418674363908577290640367103862611763 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947024854099797887886724230778732596591791070992906211117061578609412910438282634918481417849590991966542382154145997 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH1)) = N3.frac (947024854099797887886724230778732596591791070992906211117061578609412910438282634918481417849590991966542382154145997) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947024854099797887886724230778732596591791070992906211117061578609412910438282634918481417849590991966542382154145997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947024854099797887886724230778732596591791070992906211117061578609412910438282634918481417849590991966542382154145997 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082E2AtanDown ^ 2)) * q11EdgeS005G009082E2AtanH1)) = q11EdgeS005G009082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E2AtanDown ^ 2) 0 5 q11EdgeS005G009082E2AtanH1 q11EdgeS005G009082E2AtanH0 q11EdgeS005G009082E2AtanH1_exact hBridge33
theorem q11EdgeS005G009082E2AtanP0_exact : (q11EdgeS005G009082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G009082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bec795bd10d65fea : q11EdgeS005G009082E2AtanP1 = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanP1_exact : (q11EdgeS005G009082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G009082E2AtanP1 = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bec795bd10d65fea
  have hBridge2 : q11EdgeS005G009082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge10 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (260157052187721176049 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E2AtanP0 * (q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (260157052187721176049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (260157052187721176049 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E2AtanP0 * (q11EdgeS005G009082E2AtanDown ^ 2)) = q11EdgeS005G009082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2AtanDown ^ 2) 0 q11EdgeS005G009082E2AtanP0 q11EdgeS005G009082E2AtanP1 q11EdgeS005G009082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f3eb29c8da9f6d3 : q11EdgeS005G009082E2AtanP2 = N3.frac (67681691803004679553000935033219651250401) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanP2_exact : (q11EdgeS005G009082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G009082E2AtanP2 = N3.frac (67681691803004679553000935033219651250401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8f3eb29c8da9f6d3
  have hBridge2 : q11EdgeS005G009082E2AtanP1 = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bec795bd10d65fea
  have hBridge3 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge10 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (260157052187721176049 : Int) * (260157052187721176049 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (67681691803004679553000935033219651250401 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E2AtanP1 * (q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (67681691803004679553000935033219651250401) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67681691803004679553000935033219651250401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (67681691803004679553000935033219651250401 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E2AtanP1 * (q11EdgeS005G009082E2AtanDown ^ 2)) = q11EdgeS005G009082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2AtanDown ^ 2) 1 q11EdgeS005G009082E2AtanP1 q11EdgeS005G009082E2AtanP2 q11EdgeS005G009082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_826d9363a75a3f2b : q11EdgeS005G009082E2AtanP3 = N3.frac (17607869426547548956959402689025665689405075793514909102845649) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanP3_exact : (q11EdgeS005G009082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G009082E2AtanP3 = N3.frac (17607869426547548956959402689025665689405075793514909102845649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_826d9363a75a3f2b
  have hBridge2 : q11EdgeS005G009082E2AtanP2 = N3.frac (67681691803004679553000935033219651250401) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8f3eb29c8da9f6d3
  have hBridge3 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge10 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67681691803004679553000935033219651250401 : Int) * (260157052187721176049 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (17607869426547548956959402689025665689405075793514909102845649 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E2AtanP2 * (q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (17607869426547548956959402689025665689405075793514909102845649) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17607869426547548956959402689025665689405075793514909102845649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (17607869426547548956959402689025665689405075793514909102845649 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E2AtanP2 * (q11EdgeS005G009082E2AtanDown ^ 2)) = q11EdgeS005G009082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2AtanDown ^ 2) 2 q11EdgeS005G009082E2AtanP2 q11EdgeS005G009082E2AtanP3 q11EdgeS005G009082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_535eb0525895cc1e : q11EdgeS005G009082E2AtanP4 = N3.frac (4580811405316910830936970199276612294025643141437628657352889479068268722802660801) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanP4_exact : (q11EdgeS005G009082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G009082E2AtanP4 = N3.frac (4580811405316910830936970199276612294025643141437628657352889479068268722802660801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_535eb0525895cc1e
  have hBridge2 : q11EdgeS005G009082E2AtanP3 = N3.frac (17607869426547548956959402689025665689405075793514909102845649) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_826d9363a75a3f2b
  have hBridge3 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge10 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17607869426547548956959402689025665689405075793514909102845649 : Int) * (260157052187721176049 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4580811405316910830936970199276612294025643141437628657352889479068268722802660801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E2AtanP3 * (q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (4580811405316910830936970199276612294025643141437628657352889479068268722802660801) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4580811405316910830936970199276612294025643141437628657352889479068268722802660801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4580811405316910830936970199276612294025643141437628657352889479068268722802660801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E2AtanP3 * (q11EdgeS005G009082E2AtanDown ^ 2)) = q11EdgeS005G009082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2AtanDown ^ 2) 3 q11EdgeS005G009082E2AtanP3 q11EdgeS005G009082E2AtanP4 q11EdgeS005G009082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_491a77eb7a2b42e1 : q11EdgeS005G009082E2AtanP5 = N3.frac (1191730391835139951788195477586809845361740080975538020441908346696245761887159785146997320910152355249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanP5_exact : (q11EdgeS005G009082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G009082E2AtanP5 = N3.frac (1191730391835139951788195477586809845361740080975538020441908346696245761887159785146997320910152355249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_491a77eb7a2b42e1
  have hBridge2 : q11EdgeS005G009082E2AtanP4 = N3.frac (4580811405316910830936970199276612294025643141437628657352889479068268722802660801) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_535eb0525895cc1e
  have hBridge3 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge10 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4580811405316910830936970199276612294025643141437628657352889479068268722802660801 : Int) * (260157052187721176049 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1191730391835139951788195477586809845361740080975538020441908346696245761887159785146997320910152355249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E2AtanP4 * (q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (1191730391835139951788195477586809845361740080975538020441908346696245761887159785146997320910152355249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1191730391835139951788195477586809845361740080975538020441908346696245761887159785146997320910152355249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1191730391835139951788195477586809845361740080975538020441908346696245761887159785146997320910152355249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E2AtanP4 * (q11EdgeS005G009082E2AtanDown ^ 2)) = q11EdgeS005G009082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2AtanDown ^ 2) 4 q11EdgeS005G009082E2AtanP4 q11EdgeS005G009082E2AtanP5 q11EdgeS005G009082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b0ba3fc0e278288 : q11EdgeS005G009082E2AtanP6 = N3.frac (310037065742347910553267122922901739061985337718274931341871101128557674407745924551385866160055693034742625139109518231201) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanP6_exact : (q11EdgeS005G009082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G009082E2AtanP6 = N3.frac (310037065742347910553267122922901739061985337718274931341871101128557674407745924551385866160055693034742625139109518231201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0b0ba3fc0e278288
  have hBridge2 : q11EdgeS005G009082E2AtanP5 = N3.frac (1191730391835139951788195477586809845361740080975538020441908346696245761887159785146997320910152355249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_491a77eb7a2b42e1
  have hBridge3 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16129384743 : Int) * (16129384743 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (260157052187721176049 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E2AtanDown ^ 2) = (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanDown) := pow_two q11EdgeS005G009082E2AtanDown
  have hBridge10 : (q11EdgeS005G009082E2AtanDown ^ 2) = N3.frac (260157052187721176049) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1191730391835139951788195477586809845361740080975538020441908346696245761887159785146997320910152355249 : Int) * (260157052187721176049 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (310037065742347910553267122922901739061985337718274931341871101128557674407745924551385866160055693034742625139109518231201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E2AtanP5 * (q11EdgeS005G009082E2AtanDown ^ 2)) = N3.frac (310037065742347910553267122922901739061985337718274931341871101128557674407745924551385866160055693034742625139109518231201) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (310037065742347910553267122922901739061985337718274931341871101128557674407745924551385866160055693034742625139109518231201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (310037065742347910553267122922901739061985337718274931341871101128557674407745924551385866160055693034742625139109518231201 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E2AtanP5 * (q11EdgeS005G009082E2AtanDown ^ 2)) = q11EdgeS005G009082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E2AtanDown ^ 2) 5 q11EdgeS005G009082E2AtanP5 q11EdgeS005G009082E2AtanP6 q11EdgeS005G009082E2AtanP5_exact hBridge19
def q11EdgeS005G009082E2AtanSeries : QI := ⟨((15003832296037563890071236315723882897515854749452083695534182725920432260553351070980057253463232945280824388080283675918930507984587777845474743022073 : Rat) / (5005 * 2 ^ 494)), ((15003832296270388720782085935722697556021014744537036088395691308781303797165050271736081970914259351900735177239271400789031165001670874037744683716103 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS005G009082E2AtanShifted : QI := ⟨((17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009 : Rat) / (477313995361328125 * 2 ^ 494)), ((17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G009082E2AtanPositive : QI := ⟨((17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009 : Rat) / (477313995361328125 * 2 ^ 494)), ((17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151 : Rat) / (477313995361328125 * 2 ^ 494))⟩
def q11EdgeS005G009082E2AtanValue : QI := ⟨((-771980595325 : Rat) / 1099511627776), ((-771980595323 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_da7bed236bd9e0b5 : q11EdgeS005G009082E2AtanSeries.lo = N3.frac (15003832296037563890071236315723882897515854749452083695534182725920432260553351070980057253463232945280824388080283675918930507984587777845474743022073) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a027e3dde3b2e63 : q11EdgeS005G009082E2AtanSeries.hi = N3.frac (15003832296270388720782085935722697556021014744537036088395691308781303797165050271736081970914259351900735177239271400789031165001670874037744683716103) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanSeries_exact : atser q11EdgeS005G009082E2AtanRatio = q11EdgeS005G009082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082E2AtanRatio q11EdgeS005G009082E2AtanDown q11EdgeS005G009082E2AtanUp q11EdgeS005G009082E2AtanH0 q11EdgeS005G009082E2AtanP6 q11EdgeS005G009082E2AtanSeries
    q11EdgeS005G009082E2AtanDown_exact q11EdgeS005G009082E2AtanUp_exact q11EdgeS005G009082E2AtanH0_exact q11EdgeS005G009082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E2AtanDown = N3.frac (16129384743) (274877906944) := by simp only [q11EdgeS005G009082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082E2AtanUp = N3.frac (64517538973) (1099511627776) := by simp only [q11EdgeS005G009082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082E2AtanH0 = N3.frac (947024854099797887886724230778732596591791070992906211117061578609412910438282634918481417849590991966542382154145997) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0f2bdff76cb54ace
  have hBridge7 : q11EdgeS005G009082E2AtanP6 = N3.frac (310037065742347910553267122922901739061985337718274931341871101128557674407745924551385866160055693034742625139109518231201) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0b0ba3fc0e278288
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (16129384743 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G009082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (16129384743 : Int) * (947024854099797887886724230778732596591791070992906211117061578609412910438282634918481417849590991966542382154145997 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (15274928232959081052263754320170900552344408699516611302821470013014159753810461374775993229792200814615384265179957918206323771 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanH0) = N3.frac (15274928232959081052263754320170900552344408699516611302821470013014159753810461374775993229792200814615384265179957918206323771) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16129384743 : Int) * (310037065742347910553267122922901739061985337718274931341871101128557674407745924551385866160055693034742625139109518231201 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5000707117949114357475795421276156875314553437482846109864948255615568235187858676479552309147842291264869066850521315964413755966343 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanP6) = N3.frac (5000707117949114357475795421276156875314553437482846109864948255615568235187858676479552309147842291264869066850521315964413755966343) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (5000707117949114357475795421276156875314553437482846109864948255615568235187858676479552309147842291264869066850521315964413755966343 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5000707117949114357475795421276156875314553437482846109864948255615568235187858676479552309147842291264869066850521315964413755966343 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanP6) / (13 : Rat)) = N3.frac (5000707117949114357475795421276156875314553437482846109864948255615568235187858676479552309147842291264869066850521315964413755966343) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((15274928232959081052263754320170900552344408699516611302821470013014159753810461374775993229792200814615384265179957918206323771 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5000707117949114357475795421276156875314553437482846109864948255615568235187858676479552309147842291264869066850521315964413755966343 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15003832296037563890071236315723882897515854749452083695534182725920432260553351070980057253463232945280824388080283675918930507984587777845474743022073 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanH0) - ((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanP6) / (13 : Rat))) = N3.frac (15003832296037563890071236315723882897515854749452083695534182725920432260553351070980057253463232945280824388080283675918930507984587777845474743022073) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((15274928232959081052263754320170900552344408699516611302821470013014159753810461374775993229792200814615384265179957918206323771 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5000707117949114357475795421276156875314553437482846109864948255615568235187858676479552309147842291264869066850521315964413755966343 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15003832296037567740615717136541938153878329132092877687740329587711936856563507894967598348114413834536102431918847949868111982886001070444066837106183 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanH0) + ((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanP6) / (13 : Rat))) = N3.frac (15003832296037567740615717136541938153878329132092877687740329587711936856563507894967598348114413834536102431918847949868111982886001070444066837106183) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((64517538973 : Int) * 274877906944 - (16129384743 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G009082E2AtanUp - q11EdgeS005G009082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((15003832296037567740615717136541938153878329132092877687740329587711936856563507894967598348114413834536102431918847949868111982886001070444066837106183 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (15003832296270388720782085935722697556021014744537036088395691308781303797165050271736081970914259351900735177239271400789031165001670874037744683716103 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanH0) + ((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G009082E2AtanUp - q11EdgeS005G009082E2AtanDown)) = N3.frac (15003832296270388720782085935722697556021014744537036088395691308781303797165050271736081970914259351900735177239271400789031165001670874037744683716103) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G009082E2AtanSeries.lo = N3.frac (15003832296037563890071236315723882897515854749452083695534182725920432260553351070980057253463232945280824388080283675918930507984587777845474743022073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da7bed236bd9e0b5
  have hBridge52 : q11EdgeS005G009082E2AtanSeries.hi = N3.frac (15003832296270388720782085935722697556021014744537036088395691308781303797165050271736081970914259351900735177239271400789031165001670874037744683716103) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a027e3dde3b2e63
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (15003832296037563890071236315723882897515854749452083695534182725920432260553351070980057253463232945280824388080283675918930507984587777845474743022073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15003832296037563890071236315723882897515854749452083695534182725920432260553351070980057253463232945280824388080283675918930507984587777845474743022073 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanH0) - ((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanP6) / (13 : Rat))) = q11EdgeS005G009082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (15003832296270388720782085935722697556021014744537036088395691308781303797165050271736081970914259351900735177239271400789031165001670874037744683716103 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (15003832296270388720782085935722697556021014744537036088395691308781303797165050271736081970914259351900735177239271400789031165001670874037744683716103 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanH0) + ((q11EdgeS005G009082E2AtanDown * q11EdgeS005G009082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G009082E2AtanUp - q11EdgeS005G009082E2AtanDown)) = q11EdgeS005G009082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_68282deec804ed70 : q11EdgeS005G009082E2AtanShifted.lo = N3.frac (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4268c4e8731ec4ad : q11EdgeS005G009082E2AtanShifted.hi = N3.frac (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanShifted_exact : atanS q11EdgeS005G009082E2AtanReduced = q11EdgeS005G009082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082E2AtanReduced q11EdgeS005G009082E2AtanRatio q11EdgeS005G009082E2AtanIndex q11EdgeS005G009082E2AtanSeries q11EdgeS005G009082E2AtanShifted
    q11EdgeS005G009082E2AtanIndex_exact q11EdgeS005G009082E2AtanRatio_exact q11EdgeS005G009082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082E2AtanSeries.lo = N3.frac (15003832296037563890071236315723882897515854749452083695534182725920432260553351070980057253463232945280824388080283675918930507984587777845474743022073) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_da7bed236bd9e0b5
  have hBridge9 : q11EdgeS005G009082E2AtanSeries.hi = N3.frac (15003832296270388720782085935722697556021014744537036088395691308781303797165050271736081970914259351900735177239271400789031165001670874037744683716103) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a027e3dde3b2e63
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (15003832296037563890071236315723882897515854749452083695534182725920432260553351070980057253463232945280824388080283675918930507984587777845474743022073 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G009082E2AtanSeries.lo) = N3.frac (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (15003832296270388720782085935722697556021014744537036088395691308781303797165050271736081970914259351900735177239271400789031165001670874037744683716103 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) = (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G009082E2AtanSeries.hi) = N3.frac (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082E2AtanShifted.lo = N3.frac (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_68282deec804ed70
  have hBridge21 : q11EdgeS005G009082E2AtanShifted.hi = N3.frac (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4268c4e8731ec4ad
  have hInt22 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G009082E2AtanSeries.lo) = q11EdgeS005G009082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G009082E2AtanSeries.hi) = q11EdgeS005G009082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4e650bfad561e08a : q11EdgeS005G009082E2AtanPositive.lo = N3.frac (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d104595bce9fb88 : q11EdgeS005G009082E2AtanPositive.hi = N3.frac (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E2AtanPositive_exact : atanP q11EdgeS005G009082E2AtanMagnitude = q11EdgeS005G009082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082E2AtanMagnitude q11EdgeS005G009082E2AtanReduced q11EdgeS005G009082E2AtanShifted q11EdgeS005G009082E2AtanPositive
    q11EdgeS005G009082E2AtanReduced_exact q11EdgeS005G009082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E2AtanMagnitude = N3.frac (162912320776522874639) (192589239018750000000) := by simp only [q11EdgeS005G009082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (162912320776522874639 : Int) * 1 ≤ (1 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082E2AtanShifted.lo = N3.frac (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_68282deec804ed70
  have hBridge10 : q11EdgeS005G009082E2AtanShifted.hi = N3.frac (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4268c4e8731ec4ad
  have hBridge11 : q11EdgeS005G009082E2AtanPositive.lo = N3.frac (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e650bfad561e08a
  have hBridge12 : q11EdgeS005G009082E2AtanPositive.hi = N3.frac (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d104595bce9fb88
  have hInt13 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082E2AtanShifted.lo = q11EdgeS005G009082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) = (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082E2AtanShifted.hi = q11EdgeS005G009082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082E2AtanValue_exact : atanI q11EdgeS005G009082E2AtanArgument = q11EdgeS005G009082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082E2AtanArgument q11EdgeS005G009082E2AtanMagnitude q11EdgeS005G009082E2AtanPositive q11EdgeS005G009082E2AtanValue
    q11EdgeS005G009082E2AtanMagnitude_exact q11EdgeS005G009082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E2AtanArgument = N3.frac (-162912320776522874639) (192589239018750000000) := by simp only [q11EdgeS005G009082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-162912320776522874639 : Int) * 1 < (0 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082E2AtanPositive.lo = N3.frac (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4e650bfad561e08a
  have hBridge10 : q11EdgeS005G009082E2AtanPositive.hi = N3.frac (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d104595bce9fb88
  have hBridge11 : (-q11EdgeS005G009082E2AtanPositive.hi) = N3.frac (-17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (-771980595325 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) ≤ (-17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12627071542556847645427389551959501143713170566432242946283809921468172452310515526064796317918406981576293567201486127935891058834965144960231855157567935755608653824 rfl
  have hInt14 : (-17140701186453149985966912117754572938233163495001016364531404080629829051236425124925541746850493251335455296970455380803017952307135095674656446626896386573973752151 : Int) * 1099511627776 < ((-771980595325 : Int)+1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11785977667336185351549007534157369731711413346127414256919440989352117473928432800032285003695307574134540480083889102676166938469469023724115536842432064244391346175 rfl
  have hBridge15 : (rdn (-q11EdgeS005G009082E2AtanPositive.hi)) = N3.frac (-771980595325) 1099511627776 := root129_rdn_cert (-771980595325 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G009082E2AtanPositive.lo) = N3.frac (-17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009) (((477313995361328125 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((477313995361328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((-771980595323 : Int)-1) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) < (-17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12627475328252231238183779794860493015316594630801198494098653790265362649597476200767702578650002336113071441490621330647670602630310782983721624190328101065789014015 rfl
  have hInt19 : (-17140701186430946079815442029283928690397667048334806835340177057708473509270295848551996321364120711679792138496686007060934298643810149045092863828907023511246436009 : Int) * 1099511627776 ≤ (-771980595323 : Int) * ((477313995361328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11785573881640801758792617291256377860107989281758458709104597120554927276641472125329378742963712219597762605794753899964387394674123385700625767809671898934210985984 rfl
  have hBridge20 : (rup (-q11EdgeS005G009082E2AtanPositive.lo)) = N3.frac (-771980595323) 1099511627776 := root129_rup_cert (-771980595323 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G009082E2AtanValue.lo = N3.frac (-771980595325) (1099511627776) := by simp only [q11EdgeS005G009082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G009082E2AtanValue.hi = N3.frac (-771980595323) (1099511627776) := by simp only [q11EdgeS005G009082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-771980595325 : Int) * 1099511627776 = (-771980595325 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G009082E2AtanPositive.hi)) = q11EdgeS005G009082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-771980595323 : Int) * 1099511627776 = (-771980595323 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G009082E2AtanPositive.lo)) = q11EdgeS005G009082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G009082E2 : EV := ⟨⟨((-247006012179 : Rat) / 1099511627776), ((-123503006087 : Rat) / 549755813888)⟩, ⟨((885239076637 : Rat) / 2199023255552), ((885239076639 : Rat) / 2199023255552)⟩, ⟨((-771980595325 : Rat) / 1099511627776), ((-771980595323 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G009082E2AtU_exact : edge q11EdgeS005G009082E2U q11EdgeS005G009082Y = q11EdgeS005G009082E2 := by
  refine q11Edge082_exact q11EdgeS005G009082E2U q11EdgeS005G009082Y q11EdgeS005G009082E2LogArgument q11EdgeS005G009082E2AtanArgument q11EdgeS005G009082E2LogValue q11EdgeS005G009082E2AtanValue q11EdgeS005G009082E2
    q11EdgeS005G009082E2LogArgument_exact q11EdgeS005G009082E2AtanArgument_exact q11EdgeS005G009082E2LogValue_exact q11EdgeS005G009082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E2U = N3.frac (-162912320776522874639) (168657192715339445000) := by simp only [q11EdgeS005G009082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (168657192715339445000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-162912320776522874639 : Int) * 1 < (0 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge19 : q11EdgeS005G009082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082E2LogValue.lo = N3.frac (885239076637) (1099511627776) := by simp only [q11EdgeS005G009082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082E2LogValue.hi = N3.frac (885239076639) (1099511627776) := by simp only [q11EdgeS005G009082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (885239076637 : Int) * (2199023255552 : Int) = (885239076637 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.lo) = N3.frac (885239076637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (885239076639 : Int) * (2199023255552 : Int) = (885239076639 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.hi) = N3.frac (885239076639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082E2AtanValue.lo = N3.frac (-771980595325) (1099511627776) := by simp only [q11EdgeS005G009082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082E2AtanValue.hi = N3.frac (-771980595323) (1099511627776) := by simp only [q11EdgeS005G009082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((885239076639 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1313784178913 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1313784178913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-162912320776522874639 : Int) * (-1313784178913 : Int) * (370881088997146805152660848640000 : Int) = (214031629586195375424761046287407 : Int) * 168657192715339445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.hi) - (1 : Rat))) = N3.frac (214031629586195375424761046287407) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (-771980595325 : Int) * (2318006806232167532204130304 : Int) = (-1858439442386041797966796875 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082E2AtanValue.lo) = N3.frac (-1858439442386041797966796875) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((214031629586195375424761046287407 : Int) * 2318006806232167532204130304 + (-1858439442386041797966796875 : Int) * 370881088997146805152660848640000) * (370881088997146805152660848640000 : Int) = (-83318681195571312249926453712593 : Int) * 370881088997146805152660848640000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E2AtanValue.lo)) = N3.frac (-83318681195571312249926453712593) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((885239076637 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1313784178915 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1313784178915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (5705862907648412386964013056000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-162912320776522874639 : Int) * (-1313784178915 : Int) * (5705862907648412386964013056000 : Int) = (3292794301331095385635601415949 : Int) * 168657192715339445000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.lo) - (1 : Rat))) = N3.frac (3292794301331095385635601415949) (5705862907648412386964013056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (-771980595323 : Int) * (2318006806232167532204130304 : Int) = (-1858439442381227066991328125 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082E2AtanValue.hi) = N3.frac (-1858439442381227066991328125) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5705862907648412386964013056000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (74176217799429361030532169728000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3292794301331095385635601415949 : Int) * 2318006806232167532204130304 + (-1858439442381227066991328125 : Int) * 5705862907648412386964013056000) * (74176217799429361030532169728000 : Int) = (-16663736238895026130459681592663 : Int) * 5705862907648412386964013056000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E2AtanValue.hi)) = N3.frac (-16663736238895026130459681592663) (74176217799429361030532169728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (370881088997146805152660848640000 : Nat) := by decide +kernel
  have hInt79 : (-247006012179 : Int) * 370881088997146805152660848640000 ≤ (-83318681195571312249926453712593 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-83318681195571312249926453712593 : Int) * 1099511627776 < ((-247006012179 : Int)+1) * 370881088997146805152660848640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E2AtanValue.lo))) = N3.frac (-247006012179) 1099511627776 := root129_rdn_cert (-247006012179 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (74176217799429361030532169728000 : Nat) := by decide +kernel
  have hInt83 : ((-247006012174 : Int)-1) * 74176217799429361030532169728000 < (-16663736238895026130459681592663 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-16663736238895026130459681592663 : Int) * 1099511627776 ≤ (-247006012174 : Int) * 74176217799429361030532169728000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E2AtanValue.hi))) = N3.frac (-247006012174) 1099511627776 := root129_rup_cert (-247006012174 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082E2.g.lo = N3.frac (-247006012179) (1099511627776) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-247006012179 : Int) * 1099511627776 = (-247006012179 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E2AtanValue.lo))) = q11EdgeS005G009082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082E2.g.hi = N3.frac (-123503006087) (549755813888) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-247006012174 : Int) * 549755813888 = (-123503006087 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E2AtanValue.hi))) = q11EdgeS005G009082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082E2.l.lo = N3.frac (885239076637) (2199023255552) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (885239076637 : Int) * 2199023255552 = (885239076637 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.lo) = q11EdgeS005G009082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082E2.l.hi = N3.frac (885239076639) (2199023255552) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (885239076639 : Int) * 2199023255552 = (885239076639 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E2LogValue.hi) = q11EdgeS005G009082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082E2.a.lo = N3.frac (-771980595325) (1099511627776) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-771980595325 : Int) * 1099511627776 = (-771980595325 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082E2AtanValue.lo = q11EdgeS005G009082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082E2.a.hi = N3.frac (-771980595323) (1099511627776) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-771980595323 : Int) * 1099511627776 = (-771980595323 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082E2AtanValue.hi = q11EdgeS005G009082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082E2_exact : edge (q11EdgeS005G009082X - 2) q11EdgeS005G009082Y = q11EdgeS005G009082E2 := by
  rw [q11EdgeS005G009082E2U_exact]
  exact q11EdgeS005G009082E2AtU_exact

end Li2Lean.P0.Q11Data
end
