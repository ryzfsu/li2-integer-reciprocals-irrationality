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

def q11EdgeS005G009082E0U : Rat := ((174402064654156015361 : Rat) / 168657192715339445000)
def q11EdgeS005G009082E0LogArgument : Rat := ((67506695141453632404719865140980867960321 : Rat) / 28445248654619148752787401572908025000000)
def q11EdgeS005G009082E0AtanArgument : Rat := ((174402064654156015361 : Rat) / 192589239018750000000)
theorem q11EdgeS005G009082E0U_exact : q11EdgeS005G009082X = q11EdgeS005G009082E0U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E0U = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (174402064654156015361 : Int) * 168657192715339445000 = (174402064654156015361 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082X = q11EdgeS005G009082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G009082E0LogArgument_exact : q11EdgeS005G009082E0U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082E0LogArgument := by
  have hBridge1 : q11EdgeS005G009082E0U = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (174402064654156015361 : Int) * (174402064654156015361 : Int) * (28445248654619148752787401572908025000000 : Int) = (30416080155632414941868302640980867960321 : Int) * 168657192715339445000 * 168657192715339445000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E0U * q11EdgeS005G009082E0U) = N3.frac (30416080155632414941868302640980867960321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0U ^ 2) = (q11EdgeS005G009082E0U * q11EdgeS005G009082E0U) := pow_two q11EdgeS005G009082E0U
  have hBridge8 : (q11EdgeS005G009082E0U ^ 2) = N3.frac (30416080155632414941868302640980867960321) (28445248654619148752787401572908025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((30416080155632414941868302640980867960321 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 28445248654619148752787401572908025000000) * (28445248654619148752787401572908025000000 : Int) = (67506695141453632404719865140980867960321 : Int) * 28445248654619148752787401572908025000000 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082E0U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (67506695141453632404719865140980867960321) (28445248654619148752787401572908025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082E0LogArgument = N3.frac (67506695141453632404719865140980867960321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (67506695141453632404719865140980867960321 : Int) * 28445248654619148752787401572908025000000 = (67506695141453632404719865140980867960321 : Int) * 28445248654619148752787401572908025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082E0U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082E0AtanArgument_exact : q11EdgeS005G009082E0U / q11EdgeS005G009082Y = q11EdgeS005G009082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G009082E0U = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (174402064654156015361 : Int) * 33731438543067889 * (192589239018750000000 : Int) = (174402064654156015361 : Int) * 168657192715339445000 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E0U / q11EdgeS005G009082Y) = N3.frac (174402064654156015361) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082E0AtanArgument = N3.frac (174402064654156015361) (192589239018750000000) := by simp only [q11EdgeS005G009082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (174402064654156015361 : Int) * 192589239018750000000 = (174402064654156015361 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082E0U / q11EdgeS005G009082Y) = q11EdgeS005G009082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082E0LogK : Int := 1
def q11EdgeS005G009082E0LogDown : Rat := ((1304688828035 : Rat) / 1099511627776)
def q11EdgeS005G009082E0LogUp : Rat := ((326172207009 : Rat) / 274877906944)
def q11EdgeS005G009082E0LogY : Rat := ((205177200259 : Rat) / 2404200455811)
theorem q11EdgeS005G009082E0LogK_exact : logRed q11EdgeS005G009082E0LogArgument = q11EdgeS005G009082E0LogK := by
  have hBridge1 : q11EdgeS005G009082E0LogArgument = N3.frac (67506695141453632404719865140980867960321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (28445248654619148752787401572908025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (14181030885958665652925603745349188334081 : Int) * 67506695141453632404719865140980867960321 + (-33654637385442365559948170664920170703616 : Int) * 28445248654619148752787401572908025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082E0LogArgument.num = (67506695141453632404719865140980867960321 : Int) ∧ q11EdgeS005G009082E0LogArgument.den = (28445248654619148752787401572908025000000 : Nat) := N3.canonical hInt2 (14181030885958665652925603745349188334081) (-33654637385442365559948170664920170703616) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 67506695141453632404719865140980867960321 := by decide +kernel
  have hInt6 : (67506695141453632404719865140980867960321 : Nat) < 2 ^ (135 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 67506695141453632404719865140980867960321 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (67506695141453632404719865140980867960321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (67506695141453632404719865140980867960321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082E0LogArgument / pow2z (1 : Int)) = N3.frac (67506695141453632404719865140980867960321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (67506695141453632404719865140980867960321 : Int) * 3 ≤ (4 : Int) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082E0LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (56890497309238297505574803145816050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 56890497309238297505574803145816050000000 ≤ (67506695141453632404719865140980867960321 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082E0LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082E0LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 67506695141453632404719865140980867960321 : Int) - (Nat.log2 28445248654619148752787401572908025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082E0LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G009082E0LogDown_exact : rdn (q11EdgeS005G009082E0LogArgument / pow2z q11EdgeS005G009082E0LogK) = q11EdgeS005G009082E0LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G009082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E0LogArgument = N3.frac (67506695141453632404719865140980867960321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67506695141453632404719865140980867960321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (67506695141453632404719865140980867960321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E0LogArgument / pow2z q11EdgeS005G009082E0LogK) = N3.frac (67506695141453632404719865140980867960321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : (1304688828035 : Int) * 56890497309238297505574803145816050000000 ≤ (67506695141453632404719865140980867960321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (67506695141453632404719865140980867960321 : Int) * 1099511627776 < ((1304688828035 : Int)+1) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082E0LogArgument / pow2z q11EdgeS005G009082E0LogK)) = N3.frac (1304688828035) 1099511627776 := root129_rdn_cert (1304688828035 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082E0LogDown = N3.frac (1304688828035) (1099511627776) := by simp only [q11EdgeS005G009082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1304688828035 : Int) * 1099511627776 = (1304688828035 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082E0LogArgument / pow2z q11EdgeS005G009082E0LogK)) = q11EdgeS005G009082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082E0LogUp_exact : rup (q11EdgeS005G009082E0LogArgument / pow2z q11EdgeS005G009082E0LogK) = q11EdgeS005G009082E0LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082E0LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G009082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G009082E0LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E0LogArgument = N3.frac (67506695141453632404719865140980867960321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (28445248654619148752787401572908025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (56890497309238297505574803145816050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (67506695141453632404719865140980867960321 : Int) * 1 * (56890497309238297505574803145816050000000 : Int) = (67506695141453632404719865140980867960321 : Int) * 28445248654619148752787401572908025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E0LogArgument / pow2z q11EdgeS005G009082E0LogK) = N3.frac (67506695141453632404719865140980867960321) (56890497309238297505574803145816050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (56890497309238297505574803145816050000000 : Nat) := by decide +kernel
  have hInt17 : ((1304688828036 : Int)-1) * 56890497309238297505574803145816050000000 < (67506695141453632404719865140980867960321 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (67506695141453632404719865140980867960321 : Int) * 1099511627776 ≤ (1304688828036 : Int) * 56890497309238297505574803145816050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082E0LogArgument / pow2z q11EdgeS005G009082E0LogK)) = N3.frac (1304688828036) 1099511627776 := root129_rup_cert (1304688828036 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082E0LogUp = N3.frac (326172207009) (274877906944) := by simp only [q11EdgeS005G009082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1304688828036 : Int) * 274877906944 = (326172207009 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082E0LogArgument / pow2z q11EdgeS005G009082E0LogK)) = q11EdgeS005G009082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082E0LogY_exact : logCoordinate q11EdgeS005G009082E0LogDown = q11EdgeS005G009082E0LogY := by
  have hBridge1 : q11EdgeS005G009082E0LogDown = N3.frac (1304688828035) (1099511627776) := by simp only [q11EdgeS005G009082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1304688828035 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (205177200259 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082E0LogDown - (1 : Rat)) = N3.frac (205177200259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1304688828035 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2404200455811 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082E0LogDown + (1 : Rat)) = N3.frac (2404200455811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (205177200259 : Int) * 1099511627776 * (2404200455811 : Int) = (205177200259 : Int) * 1099511627776 * (2404200455811 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082E0LogDown - (1 : Rat)) / (q11EdgeS005G009082E0LogDown + (1 : Rat))) = N3.frac (205177200259) (2404200455811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082E0LogDown = ((q11EdgeS005G009082E0LogDown - (1 : Rat)) / (q11EdgeS005G009082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082E0LogDown = N3.frac (205177200259) (2404200455811) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (205177200259 : Int) * 2404200455811 = (205177200259 : Int) * 2404200455811 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082E0LogDown = q11EdgeS005G009082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082E0LogH0 : Rat := ((355735430029876610720361382305050069452161771740206614913774154349690999453690805567719753093973440730161330739797224858310836 : Rat) / 354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055)
def q11EdgeS005G009082E0LogH1 : Rat := ((20554664658637390619035197343030926968302657627384843613296884296257361234122817445199272438129624701 : Rat) / 61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455)
def q11EdgeS005G009082E0LogH2 : Rat := ((2135418413108864285115489198793285148521706208471733777049629532230129682336 : Rat) / 10621521692708168948349143947355001518840492298379912629177999697370295549855)
def q11EdgeS005G009082E0LogH3 : Rat := ((52801359322368896455420710312216339399804132956833 : Rat) / 367515267757480581912839425854023572847191870672251)
def q11EdgeS005G009082E0LogH4 : Rat := ((7106761922277235323038740 : Rat) / 63581978148940021800344931)
def q11EdgeS005G009082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082E0LogP1 : Rat := ((42097683506121789667081 : Rat) / 5780179831721820163667721)
def q11EdgeS005G009082E0LogP2 : Rat := ((1772214956581598577754168922454979700815060561 : Rat) / 33410478887043689264803584168547597531562897333841)
def q11EdgeS005G009082E0LogP3 : Rat := ((74606144346987506059392777330166255304292618218173686076075043092441 : Rat) / 193118576231057617242711708133727300342554405425089320530509085406732646361)
def q11EdgeS005G009082E0LogP4 : Rat := ((3140745852331517332106791017095910598725361277212655742091003411461932503715547118097634721 : Rat) / 1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281)
def q11EdgeS005G009082E0LogP5 : Rat := ((132218124864616939227526667514508347022322578394871612421183802560159853612838455648437040570891491748724136319401 : Rat) / 6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601)
def q11EdgeS005G009082E0LogP6 : Rat := ((5566076774323535806936189557425777738288594771626422917708995027065715681826275468239369828101528907055116935036795596568755108471338481 : Rat) / 37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321)
theorem q11EdgeS005G009082E0LogH6_exact : hsum (q11EdgeS005G009082E0LogY ^ 2) 6 0 = q11EdgeS005G009082E0LogH6 := by
  have hBridge1 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge8 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082E0LogH5_exact : hsum (q11EdgeS005G009082E0LogY ^ 2) 5 1 = q11EdgeS005G009082E0LogH5 := by
  have hBridge1 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge8 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42097683506121789667081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5780179831721820163667721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH6)) = q11EdgeS005G009082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 5 0 q11EdgeS005G009082E0LogH6 q11EdgeS005G009082E0LogH5 q11EdgeS005G009082E0LogH6_exact hBridge32
theorem q11EdgeS005G009082E0LogH4_exact : hsum (q11EdgeS005G009082E0LogY ^ 2) 4 2 = q11EdgeS005G009082E0LogH4 := by
  have hBridge1 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge8 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E0LogH4 = N3.frac (7106761922277235323038740) (63581978148940021800344931) := by simp only [q11EdgeS005G009082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63581978148940021800344931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42097683506121789667081 : Int) * (1 : Int) * (63581978148940021800344931 : Int) = (42097683506121789667081 : Int) * 5780179831721820163667721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH5) = N3.frac (42097683506121789667081) (63581978148940021800344931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63581978148940021800344931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (63581978148940021800344931 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63581978148940021800344931 + (42097683506121789667081 : Int) * 9) * (63581978148940021800344931 : Int) = (7106761922277235323038740 : Int) * 9 * 63581978148940021800344931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH5)) = N3.frac (7106761922277235323038740) (63581978148940021800344931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63581978148940021800344931 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (63581978148940021800344931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7106761922277235323038740 : Int) * 63581978148940021800344931 = (7106761922277235323038740 : Int) * 63581978148940021800344931 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH5)) = q11EdgeS005G009082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 4 1 q11EdgeS005G009082E0LogH5 q11EdgeS005G009082E0LogH4 q11EdgeS005G009082E0LogH5_exact hBridge32
theorem q11EdgeS005G009082E0LogH3_exact : hsum (q11EdgeS005G009082E0LogY ^ 2) 3 3 = q11EdgeS005G009082E0LogH3 := by
  have hBridge1 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge8 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E0LogH3 = N3.frac (52801359322368896455420710312216339399804132956833) (367515267757480581912839425854023572847191870672251) := by simp only [q11EdgeS005G009082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E0LogH4 = N3.frac (7106761922277235323038740) (63581978148940021800344931) := by simp only [q11EdgeS005G009082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (63581978148940021800344931 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (367515267757480581912839425854023572847191870672251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42097683506121789667081 : Int) * (7106761922277235323038740 : Int) * (367515267757480581912839425854023572847191870672251 : Int) = (299178214157384753586506618784400421633865717940 : Int) * 5780179831721820163667721 * 63581978148940021800344931 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH4) = N3.frac (299178214157384753586506618784400421633865717940) (367515267757480581912839425854023572847191870672251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (367515267757480581912839425854023572847191870672251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (367515267757480581912839425854023572847191870672251 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 367515267757480581912839425854023572847191870672251 + (299178214157384753586506618784400421633865717940 : Int) * 7) * (367515267757480581912839425854023572847191870672251 : Int) = (52801359322368896455420710312216339399804132956833 : Int) * 7 * 367515267757480581912839425854023572847191870672251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH4)) = N3.frac (52801359322368896455420710312216339399804132956833) (367515267757480581912839425854023572847191870672251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367515267757480581912839425854023572847191870672251 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (367515267757480581912839425854023572847191870672251 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (52801359322368896455420710312216339399804132956833 : Int) * 367515267757480581912839425854023572847191870672251 = (52801359322368896455420710312216339399804132956833 : Int) * 367515267757480581912839425854023572847191870672251 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH4)) = q11EdgeS005G009082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 3 2 q11EdgeS005G009082E0LogH4 q11EdgeS005G009082E0LogH3 q11EdgeS005G009082E0LogH4_exact hBridge32
theorem q11EdgeS005G009082E0LogH2_exact : hsum (q11EdgeS005G009082E0LogY ^ 2) 2 4 = q11EdgeS005G009082E0LogH2 := by
  have hBridge1 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge8 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E0LogH2 = N3.frac (2135418413108864285115489198793285148521706208471733777049629532230129682336) (10621521692708168948349143947355001518840492298379912629177999697370295549855) := by simp only [q11EdgeS005G009082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E0LogH3 = N3.frac (52801359322368896455420710312216339399804132956833) (367515267757480581912839425854023572847191870672251) := by simp only [q11EdgeS005G009082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (367515267757480581912839425854023572847191870672251 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2124304338541633789669828789471000303768098459675982525835599939474059109971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42097683506121789667081 : Int) * (52801359322368896455420710312216339399804132956833 : Int) * (2124304338541633789669828789471000303768098459675982525835599939474059109971 : Int) = (2222814913446099089132081864456968950721549759150250242805918551214114473 : Int) * 5780179831721820163667721 * 367515267757480581912839425854023572847191870672251 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH3) = N3.frac (2222814913446099089132081864456968950721549759150250242805918551214114473) (2124304338541633789669828789471000303768098459675982525835599939474059109971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2124304338541633789669828789471000303768098459675982525835599939474059109971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (10621521692708168948349143947355001518840492298379912629177999697370295549855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2124304338541633789669828789471000303768098459675982525835599939474059109971 + (2222814913446099089132081864456968950721549759150250242805918551214114473 : Int) * 5) * (10621521692708168948349143947355001518840492298379912629177999697370295549855 : Int) = (2135418413108864285115489198793285148521706208471733777049629532230129682336 : Int) * 5 * 2124304338541633789669828789471000303768098459675982525835599939474059109971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH3)) = N3.frac (2135418413108864285115489198793285148521706208471733777049629532230129682336) (10621521692708168948349143947355001518840492298379912629177999697370295549855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10621521692708168948349143947355001518840492298379912629177999697370295549855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (10621521692708168948349143947355001518840492298379912629177999697370295549855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2135418413108864285115489198793285148521706208471733777049629532230129682336 : Int) * 10621521692708168948349143947355001518840492298379912629177999697370295549855 = (2135418413108864285115489198793285148521706208471733777049629532230129682336 : Int) * 10621521692708168948349143947355001518840492298379912629177999697370295549855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH3)) = q11EdgeS005G009082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 2 3 q11EdgeS005G009082E0LogH3 q11EdgeS005G009082E0LogH2 q11EdgeS005G009082E0LogH3_exact hBridge32
theorem q11EdgeS005G009082E0LogH1_exact : hsum (q11EdgeS005G009082E0LogY ^ 2) 1 5 = q11EdgeS005G009082E0LogH1 := by
  have hBridge1 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge8 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E0LogH1 = N3.frac (20554664658637390619035197343030926968302657627384843613296884296257361234122817445199272438129624701) (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455) := by simp only [q11EdgeS005G009082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E0LogH2 = N3.frac (2135418413108864285115489198793285148521706208471733777049629532230129682336) (10621521692708168948349143947355001518840492298379912629177999697370295549855) := by simp only [q11EdgeS005G009082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (10621521692708168948349143947355001518840492298379912629177999697370295549855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42097683506121789667081 : Int) * (2135418413108864285115489198793285148521706208471733777049629532230129682336 : Int) * (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 : Int) = (89896168508201802095509976856655461793634477360535064731757133740880562783461940003505157726381216 : Int) * 5780179831721820163667721 * 10621521692708168948349143947355001518840492298379912629177999697370295549855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH2) = N3.frac (89896168508201802095509976856655461793634477360535064731757133740880562783461940003505157726381216) (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 + (89896168508201802095509976856655461793634477360535064731757133740880562783461940003505157726381216 : Int) * 3) * (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 : Int) = (20554664658637390619035197343030926968302657627384843613296884296257361234122817445199272438129624701 : Int) * 3 * 61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH2)) = N3.frac (20554664658637390619035197343030926968302657627384843613296884296257361234122817445199272438129624701) (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20554664658637390619035197343030926968302657627384843613296884296257361234122817445199272438129624701 : Int) * 61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 = (20554664658637390619035197343030926968302657627384843613296884296257361234122817445199272438129624701 : Int) * 61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH2)) = q11EdgeS005G009082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 1 4 q11EdgeS005G009082E0LogH2 q11EdgeS005G009082E0LogH1 q11EdgeS005G009082E0LogH2_exact hBridge32
theorem q11EdgeS005G009082E0LogH0_exact : hsum (q11EdgeS005G009082E0LogY ^ 2) 0 6 = q11EdgeS005G009082E0LogH0 := by
  have hBridge1 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge8 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082E0LogH0 = N3.frac (355735430029876610720361382305050069452161771740206614913774154349690999453690805567719753093973440730161330739797224858310836) (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055) := by simp only [q11EdgeS005G009082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082E0LogH1 = N3.frac (20554664658637390619035197343030926968302657627384843613296884296257361234122817445199272438129624701) (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455) := by simp only [q11EdgeS005G009082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (42097683506121789667081 : Int) * (20554664658637390619035197343030926968302657627384843613296884296257361234122817445199272438129624701 : Int) * (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 : Int) = (865303767373783745263574201135758927467234247167280430205964413772072610200071697340013843435566465617201107868658264167781 : Int) * 5780179831721820163667721 * 61394305470387566450819062098522814519527069450072925645695381487549442014018066515587301841209730455 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH1) = N3.frac (865303767373783745263574201135758927467234247167280430205964413772072610200071697340013843435566465617201107868658264167781) (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 + (865303767373783745263574201135758927467234247167280430205964413772072610200071697340013843435566465617201107868658264167781 : Int) * 1) * (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 : Int) = (355735430029876610720361382305050069452161771740206614913774154349690999453690805567719753093973440730161330739797224858310836 : Int) * 1 * 354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH1)) = N3.frac (355735430029876610720361382305050069452161771740206614913774154349690999453690805567719753093973440730161330739797224858310836) (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (355735430029876610720361382305050069452161771740206614913774154349690999453690805567719753093973440730161330739797224858310836 : Int) * 354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 = (355735430029876610720361382305050069452161771740206614913774154349690999453690805567719753093973440730161330739797224858310836 : Int) * 354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082E0LogY ^ 2) * q11EdgeS005G009082E0LogH1)) = q11EdgeS005G009082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 0 5 q11EdgeS005G009082E0LogH1 q11EdgeS005G009082E0LogH0 q11EdgeS005G009082E0LogH1_exact hBridge32
theorem q11EdgeS005G009082E0LogP0_exact : (q11EdgeS005G009082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082E0LogP0 := by
  have hBridge1 : q11EdgeS005G009082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082E0LogP1_exact : (q11EdgeS005G009082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082E0LogP1 := by
  have hBridge1 : q11EdgeS005G009082E0LogP1 = N3.frac (42097683506121789667081) (5780179831721820163667721) := by simp only [q11EdgeS005G009082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge10 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (42097683506121789667081 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 1 * 5780179831721820163667721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E0LogP0 * (q11EdgeS005G009082E0LogY ^ 2)) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42097683506121789667081 : Int) * 5780179831721820163667721 = (42097683506121789667081 : Int) * 5780179831721820163667721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E0LogP0 * (q11EdgeS005G009082E0LogY ^ 2)) = q11EdgeS005G009082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 0 q11EdgeS005G009082E0LogP0 q11EdgeS005G009082E0LogP1 q11EdgeS005G009082E0LogP0_exact hBridge19
theorem q11EdgeS005G009082E0LogP2_exact : (q11EdgeS005G009082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082E0LogP2 := by
  have hBridge1 : q11EdgeS005G009082E0LogP2 = N3.frac (1772214956581598577754168922454979700815060561) (33410478887043689264803584168547597531562897333841) := by simp only [q11EdgeS005G009082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E0LogP1 = N3.frac (42097683506121789667081) (5780179831721820163667721) := by simp only [q11EdgeS005G009082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge10 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge9.trans hBridge8
  have hInt11 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33410478887043689264803584168547597531562897333841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42097683506121789667081 : Int) * (42097683506121789667081 : Int) * (33410478887043689264803584168547597531562897333841 : Int) = (1772214956581598577754168922454979700815060561 : Int) * 5780179831721820163667721 * 5780179831721820163667721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E0LogP1 * (q11EdgeS005G009082E0LogY ^ 2)) = N3.frac (1772214956581598577754168922454979700815060561) (33410478887043689264803584168547597531562897333841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33410478887043689264803584168547597531562897333841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33410478887043689264803584168547597531562897333841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1772214956581598577754168922454979700815060561 : Int) * 33410478887043689264803584168547597531562897333841 = (1772214956581598577754168922454979700815060561 : Int) * 33410478887043689264803584168547597531562897333841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E0LogP1 * (q11EdgeS005G009082E0LogY ^ 2)) = q11EdgeS005G009082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 1 q11EdgeS005G009082E0LogP1 q11EdgeS005G009082E0LogP2 q11EdgeS005G009082E0LogP1_exact hBridge19
theorem q11EdgeS005G009082E0LogP3_exact : (q11EdgeS005G009082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082E0LogP3 := by
  have hBridge1 : q11EdgeS005G009082E0LogP3 = N3.frac (74606144346987506059392777330166255304292618218173686076075043092441) (193118576231057617242711708133727300342554405425089320530509085406732646361) := by simp only [q11EdgeS005G009082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E0LogP2 = N3.frac (1772214956581598577754168922454979700815060561) (33410478887043689264803584168547597531562897333841) := by simp only [q11EdgeS005G009082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge10 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge9.trans hBridge8
  have hInt11 : (33410478887043689264803584168547597531562897333841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (193118576231057617242711708133727300342554405425089320530509085406732646361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1772214956581598577754168922454979700815060561 : Int) * (42097683506121789667081 : Int) * (193118576231057617242711708133727300342554405425089320530509085406732646361 : Int) = (74606144346987506059392777330166255304292618218173686076075043092441 : Int) * 33410478887043689264803584168547597531562897333841 * 5780179831721820163667721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E0LogP2 * (q11EdgeS005G009082E0LogY ^ 2)) = N3.frac (74606144346987506059392777330166255304292618218173686076075043092441) (193118576231057617242711708133727300342554405425089320530509085406732646361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (193118576231057617242711708133727300342554405425089320530509085406732646361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (193118576231057617242711708133727300342554405425089320530509085406732646361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (74606144346987506059392777330166255304292618218173686076075043092441 : Int) * 193118576231057617242711708133727300342554405425089320530509085406732646361 = (74606144346987506059392777330166255304292618218173686076075043092441 : Int) * 193118576231057617242711708133727300342554405425089320530509085406732646361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E0LogP2 * (q11EdgeS005G009082E0LogY ^ 2)) = q11EdgeS005G009082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 2 q11EdgeS005G009082E0LogP2 q11EdgeS005G009082E0LogP3 q11EdgeS005G009082E0LogP2_exact hBridge19
theorem q11EdgeS005G009082E0LogP4_exact : (q11EdgeS005G009082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082E0LogP4 := by
  have hBridge1 : q11EdgeS005G009082E0LogP4 = N3.frac (3140745852331517332106791017095910598725361277212655742091003411461932503715547118097634721) (1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281) := by simp only [q11EdgeS005G009082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E0LogP3 = N3.frac (74606144346987506059392777330166255304292618218173686076075043092441) (193118576231057617242711708133727300342554405425089320530509085406732646361) := by simp only [q11EdgeS005G009082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge10 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge9.trans hBridge8
  have hInt11 : (193118576231057617242711708133727300342554405425089320530509085406732646361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (74606144346987506059392777330166255304292618218173686076075043092441 : Int) * (42097683506121789667081 : Int) * (1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281 : Int) = (3140745852331517332106791017095910598725361277212655742091003411461932503715547118097634721 : Int) * 193118576231057617242711708133727300342554405425089320530509085406732646361 * 5780179831721820163667721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E0LogP3 * (q11EdgeS005G009082E0LogY ^ 2)) = N3.frac (3140745852331517332106791017095910598725361277212655742091003411461932503715547118097634721) (1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3140745852331517332106791017095910598725361277212655742091003411461932503715547118097634721 : Int) * 1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281 = (3140745852331517332106791017095910598725361277212655742091003411461932503715547118097634721 : Int) * 1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E0LogP3 * (q11EdgeS005G009082E0LogY ^ 2)) = q11EdgeS005G009082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 3 q11EdgeS005G009082E0LogP3 q11EdgeS005G009082E0LogP4 q11EdgeS005G009082E0LogP3_exact hBridge19
theorem q11EdgeS005G009082E0LogP5_exact : (q11EdgeS005G009082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082E0LogP5 := by
  have hBridge1 : q11EdgeS005G009082E0LogP5 = N3.frac (132218124864616939227526667514508347022322578394871612421183802560159853612838455648437040570891491748724136319401) (6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601) := by simp only [q11EdgeS005G009082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E0LogP4 = N3.frac (3140745852331517332106791017095910598725361277212655742091003411461932503715547118097634721) (1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281) := by simp only [q11EdgeS005G009082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge10 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge9.trans hBridge8
  have hInt11 : (1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3140745852331517332106791017095910598725361277212655742091003411461932503715547118097634721 : Int) * (42097683506121789667081 : Int) * (6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601 : Int) = (132218124864616939227526667514508347022322578394871612421183802560159853612838455648437040570891491748724136319401 : Int) * 1116260099461592117287619310882232991264128535455871375376279663409989854800328482101587306203813281 * 5780179831721820163667721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E0LogP4 * (q11EdgeS005G009082E0LogY ^ 2)) = N3.frac (132218124864616939227526667514508347022322578394871612421183802560159853612838455648437040570891491748724136319401) (6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (132218124864616939227526667514508347022322578394871612421183802560159853612838455648437040570891491748724136319401 : Int) * 6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601 = (132218124864616939227526667514508347022322578394871612421183802560159853612838455648437040570891491748724136319401 : Int) * 6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E0LogP4 * (q11EdgeS005G009082E0LogY ^ 2)) = q11EdgeS005G009082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 4 q11EdgeS005G009082E0LogP4 q11EdgeS005G009082E0LogP5 q11EdgeS005G009082E0LogP4_exact hBridge19
theorem q11EdgeS005G009082E0LogP6_exact : (q11EdgeS005G009082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082E0LogP6 := by
  have hBridge1 : q11EdgeS005G009082E0LogP6 = N3.frac (5566076774323535806936189557425777738288594771626422917708995027065715681826275468239369828101528907055116935036795596568755108471338481) (37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321) := by simp only [q11EdgeS005G009082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082E0LogP5 = N3.frac (132218124864616939227526667514508347022322578394871612421183802560159853612838455648437040570891491748724136319401) (6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601) := by simp only [q11EdgeS005G009082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge10 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge9.trans hBridge8
  have hInt11 : (6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (132218124864616939227526667514508347022322578394871612421183802560159853612838455648437040570891491748724136319401 : Int) * (42097683506121789667081 : Int) * (37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321 : Int) = (5566076774323535806936189557425777738288594771626422917708995027065715681826275468239369828101528907055116935036795596568755108471338481 : Int) * 6452184113863687763183596510980260191358082499873442445155785271562162306245286070370540713646143168446256902398701210802601 * 5780179831721820163667721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082E0LogP5 * (q11EdgeS005G009082E0LogY ^ 2)) = N3.frac (5566076774323535806936189557425777738288594771626422917708995027065715681826275468239369828101528907055116935036795596568755108471338481) (37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5566076774323535806936189557425777738288594771626422917708995027065715681826275468239369828101528907055116935036795596568755108471338481 : Int) * 37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321 = (5566076774323535806936189557425777738288594771626422917708995027065715681826275468239369828101528907055116935036795596568755108471338481 : Int) * 37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082E0LogP5 * (q11EdgeS005G009082E0LogY ^ 2)) = q11EdgeS005G009082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0LogY ^ 2) 5 q11EdgeS005G009082E0LogP5 q11EdgeS005G009082E0LogP6 q11EdgeS005G009082E0LogP5_exact hBridge19
def q11EdgeS005G009082E0LogPositive : QI := ⟨((950248130965 : Rat) / 1099511627776), ((475124065483 : Rat) / 549755813888)⟩
theorem q11EdgeS005G009082E0LogPositive_exact : logPos q11EdgeS005G009082E0LogArgument q11EdgeS005G009082E0LogK = q11EdgeS005G009082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082E0LogArgument q11EdgeS005G009082E0LogK q11EdgeS005G009082E0LogDown q11EdgeS005G009082E0LogUp q11EdgeS005G009082E0LogY q11EdgeS005G009082E0LogH0 q11EdgeS005G009082E0LogP6 q11EdgeS005G009082E0LogPositive
    q11EdgeS005G009082E0LogDown_exact q11EdgeS005G009082E0LogUp_exact q11EdgeS005G009082E0LogY_exact q11EdgeS005G009082E0LogH0_exact q11EdgeS005G009082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E0LogDown = N3.frac (1304688828035) (1099511627776) := by simp only [q11EdgeS005G009082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082E0LogUp = N3.frac (326172207009) (274877906944) := by simp only [q11EdgeS005G009082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082E0LogY = N3.frac (205177200259) (2404200455811) := by simp only [q11EdgeS005G009082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082E0LogH0 = N3.frac (355735430029876610720361382305050069452161771740206614913774154349690999453690805567719753093973440730161330739797224858310836) (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055) := by simp only [q11EdgeS005G009082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082E0LogP6 = N3.frac (5566076774323535806936189557425777738288594771626422917708995027065715681826275468239369828101528907055116935036795596568755108471338481) (37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321) := by simp only [q11EdgeS005G009082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1304688828035 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2404200455811 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2404200455811 ≤ (205177200259 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G009082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (205177200259 : Int) * (355735430029876610720361382305050069452161771740206614913774154349690999453690805567719753093973440730161330739797224858310836 : Int) * (853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605 : Int) = (72988799566461475710831773586053317127008054260804619550199935684504926109679778010635067966552223494719578538577307825806095298441706524 : Int) * 2404200455811 * 354870126262502826975097808103914310524694537493039334483568189935918926843490733870379739250537874264544129631928566594143055 := by decide +kernel
  have hBridge21 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0) = N3.frac (72988799566461475710831773586053317127008054260804619550199935684504926109679778010635067966552223494719578538577307825806095298441706524) (853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (72988799566461475710831773586053317127008054260804619550199935684504926109679778010635067966552223494719578538577307825806095298441706524 : Int) * (853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605 : Int) = (145977599132922951421663547172106634254016108521609239100399871369009852219359556021270135933104446989439157077154615651612190596883413048 : Int) * 1 * 853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0)) = N3.frac (145977599132922951421663547172106634254016108521609239100399871369009852219359556021270135933104446989439157077154615651612190596883413048) (853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (89664137859438105540211110750694913456078970274788450734451545701020146637777733020576493737816975509226222448305312740041485426168541817571774917690399341877331 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (205177200259 : Int) * (5566076774323535806936189557425777738288594771626422917708995027065715681826275468239369828101528907055116935036795596568755108471338481 : Int) * (89664137859438105540211110750694913456078970274788450734451545701020146637777733020576493737816975509226222448305312740041485426168541817571774917690399341877331 : Int) = (1142032048982348855516703726058333379537663101393694946122605550153897471603226448595048177368349802346925125330706903650836840153153082877909866579 : Int) * 2404200455811 * 37294784485510812085118685392505534486622905911619284690688699589681930773341313240620233016166685041707572956715238235883882326636824985822286542321 := by decide +kernel
  have hBridge31 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) = N3.frac (1142032048982348855516703726058333379537663101393694946122605550153897471603226448595048177368349802346925125330706903650836840153153082877909866579) (89664137859438105540211110750694913456078970274788450734451545701020146637777733020576493737816975509226222448305312740041485426168541817571774917690399341877331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2404200455811 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (205177200259 : Int) * (205177200259 : Int) * (5780179831721820163667721 : Int) = (42097683506121789667081 : Int) * 2404200455811 * 2404200455811 := by decide +kernel
  have hBridge36 : (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) = N3.frac (42097683506121789667081) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G009082E0LogY ^ 2) = (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogY) := pow_two q11EdgeS005G009082E0LogY
  have hBridge38 : (q11EdgeS005G009082E0LogY ^ 2) = N3.frac (42097683506121789667081) (5780179831721820163667721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5780179831721820163667721 - (42097683506121789667081 : Int) * 1) * (5780179831721820163667721 : Int) = (5738082148215698374000640 : Int) * 1 * 5780179831721820163667721 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2)) = N3.frac (5738082148215698374000640) (5780179831721820163667721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (89664137859438105540211110750694913456078970274788450734451545701020146637777733020576493737816975509226222448305312740041485426168541817571774917690399341877331 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5780179831721820163667721 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (89011104111813078591298559488323375115480732880115896155072994208269000369042174950554804666438555224065731307007330842380160426944199978295626372505828107223040 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5738082148215698374000640 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1142032048982348855516703726058333379537663101393694946122605550153897471603226448595048177368349802346925125330706903650836840153153082877909866579 : Int) * 5780179831721820163667721 * (89011104111813078591298559488323375115480732880115896155072994208269000369042174950554804666438555224065731307007330842380160426944199978295626372505828107223040 : Int) = (1142032048982348855516703726058333379537663101393694946122605550153897471603226448595048177368349802346925125330706903650836840153153082877909866579 : Int) * 89664137859438105540211110750694913456078970274788450734451545701020146637777733020576493737816975509226222448305312740041485426168541817571774917690399341877331 * (5738082148215698374000640 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2))) = N3.frac (1142032048982348855516703726058333379537663101393694946122605550153897471603226448595048177368349802346925125330706903650836840153153082877909866579) (89011104111813078591298559488323375115480732880115896155072994208269000369042174950554804666438555224065731307007330842380160426944199978295626372505828107223040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (89011104111813078591298559488323375115480732880115896155072994208269000369042174950554804666438555224065731307007330842380160426944199978295626372505828107223040 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (44505552055906539295649279744161687557740366440057948077536497104134500184521087475277402333219277612032865653503665421190080213472099989147813186252914053611520 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (1142032048982348855516703726058333379537663101393694946122605550153897471603226448595048177368349802346925125330706903650836840153153082877909866579 : Int) * (44505552055906539295649279744161687557740366440057948077536497104134500184521087475277402333219277612032865653503665421190080213472099989147813186252914053611520 : Int) = (1142032048982348855516703726058333379537663101393694946122605550153897471603226448595048177368349802346925125330706903650836840153153082877909866579 : Int) * 1 * 89011104111813078591298559488323375115480732880115896155072994208269000369042174950554804666438555224065731307007330842380160426944199978295626372505828107223040 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2)))) = N3.frac (1142032048982348855516703726058333379537663101393694946122605550153897471603226448595048177368349802346925125330706903650836840153153082877909866579) (44505552055906539295649279744161687557740366440057948077536497104134500184521087475277402333219277612032865653503665421190080213472099989147813186252914053611520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G009082E0LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G009082E0LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G009082E0LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G009082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((326172207009 : Int) * 1099511627776 - (1304688828035 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G009082E0LogUp - q11EdgeS005G009082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1304688828035 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1304688828035 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1304688828035 : Int) = (1 : Int) * 1099511627776 * (1304688828035 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G009082E0LogUp - q11EdgeS005G009082E0LogDown) / q11EdgeS005G009082E0LogDown) = N3.frac (1) (1304688828035) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (44505552055906539295649279744161687557740366440057948077536497104134500184521087475277402333219277612032865653503665421190080213472099989147813186252914053611520 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (163187024204990644084047359061926187711714676946879142950967156048493167343243987409350475221804017910787174062846773211030294116064366626875315016260684863242240 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((145977599132922951421663547172106634254016108521609239100399871369009852219359556021270135933104446989439157077154615651612190596883413048 : Int) * 44505552055906539295649279744161687557740366440057948077536497104134500184521087475277402333219277612032865653503665421190080213472099989147813186252914053611520 - (1142032048982348855516703726058333379537663101393694946122605550153897471603226448595048177368349802346925125330706903650836840153153082877909866579 : Int) * 853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605) * (163187024204990644084047359061926187711714676946879142950967156048493167343243987409350475221804017910787174062846773211030294116064366626875315016260684863242240 : Int) = (27921048520796232462007315942296433678149142559130720999885200072224185725421238490278401141150158734712862271770633504735900157564188791332169790962980641700901 : Int) * 853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605 * 44505552055906539295649279744161687557740366440057948077536497104134500184521087475277402333219277612032865653503665421190080213472099989147813186252914053611520 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2))))) = N3.frac (27921048520796232462007315942296433678149142559130720999885200072224185725421238490278401141150158734712862271770633504735900157564188791332169790962980641700901) (163187024204990644084047359061926187711714676946879142950967156048493167343243987409350475221804017910787174062846773211030294116064366626875315016260684863242240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G009082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (163187024204990644084047359061926187711714676946879142950967156048493167343243987409350475221804017910787174062846773211030294116064366626875315016260684863242240 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (15562727375506462486653076082413309832736461348236002249809947590684239134144209614691779634647752562597958952221562691786794101339756643950969220758503424000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((27921048520796232462007315942296433678149142559130720999885200072224185725421238490278401141150158734712862271770633504735900157564188791332169790962980641700901 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 163187024204990644084047359061926187711714676946879142950967156048493167343243987409350475221804017910787174062846773211030294116064366626875315016260684863242240) * (15562727375506462486653076082413309832736461348236002249809947590684239134144209614691779634647752562597958952221562691786794101339756643950969220758503424000000000000000000000 : Int) = (13450019288296990213065279054617885120609930218860846206265010941700005204356854444470243744588574633532860380896716233321844754046934308377941406943278823298013771530504646933 : Int) * 163187024204990644084047359061926187711714676946879142950967156048493167343243987409350475221804017910787174062846773211030294116064366626875315016260684863242240 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2))))) + ((q11EdgeS005G009082E0LogK : Rat) * L2.lo)) = N3.frac (13450019288296990213065279054617885120609930218860846206265010941700005204356854444470243744588574633532860380896716233321844754046934308377941406943278823298013771530504646933) (15562727375506462486653076082413309832736461348236002249809947590684239134144209614691779634647752562597958952221562691786794101339756643950969220758503424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (44505552055906539295649279744161687557740366440057948077536497104134500184521087475277402333219277612032865653503665421190080213472099989147813186252914053611520 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((145977599132922951421663547172106634254016108521609239100399871369009852219359556021270135933104446989439157077154615651612190596883413048 : Int) * 44505552055906539295649279744161687557740366440057948077536497104134500184521087475277402333219277612032865653503665421190080213472099989147813186252914053611520 + (1142032048982348855516703726058333379537663101393694946122605550153897471603226448595048177368349802346925125330706903650836840153153082877909866579 : Int) * 853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605) * (489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720 : Int) = (83763145562413822091099559501710668516420711011741991587886261505487254498367101215210474405319567264040690510963532866964976024572884784479878740712255942167441 : Int) * 853178919314016418451206216589737795016756401612306997205146732533636506798262385829521865297802484833736002857206931464630600673940042605 * 44505552055906539295649279744161687557740366440057948077536497104134500184521087475277402333219277612032865653503665421190080213472099989147813186252914053611520 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2))))) = N3.frac (83763145562413822091099559501710668516420711011741991587886261505487254498367101215210474405319567264040690510963532866964976024572884784479878740712255942167441) (489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1304688828035 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((83763145562413822091099559501710668516420711011741991587886261505487254498367101215210474405319567264040690510963532866964976024572884784479878740712255942167441 : Int) * 1304688828035 + (1 : Int) * 489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720) * (489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720 : Int) = (83763145562789054148043208604728138639634004219172352728819227928435920724964295764115456791676275640900438757801644317053369376615903209886896524259476078726033 : Int) * 489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720 * 1304688828035 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2))))) + ((q11EdgeS005G009082E0LogUp - q11EdgeS005G009082E0LogDown) / q11EdgeS005G009082E0LogDown)) = N3.frac (83763145562789054148043208604728138639634004219172352728819227928435920724964295764115456791676275640900438757801644317053369376615903209886896524259476078726033) (489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G009082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (46688182126519387459959228247239929498209384044708006749429842772052717402432628844075338903943257687793876856664688075360382304019269931852907662275510272000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((83763145562789054148043208604728138639634004219172352728819227928435920724964295764115456791676275640900438757801644317053369376615903209886896524259476078726033 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720) * (46688182126519387459959228247239929498209384044708006749429842772052717402432628844075338903943257687793876856664688075360382304019269931852907662275510272000000000000000000000 : Int) = (40350057864929151635376449904413596609525591306126870006534097207901453084227015680348457528307610363667534024327259968636382195539228709771607083847750980001458988183965232321 : Int) * 489561072614971932252142077185778563135144030840637428852901468145479502029731962228051425665412053732361522188540319633090882348193099880625945048782054589726720 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2))))) + ((q11EdgeS005G009082E0LogUp - q11EdgeS005G009082E0LogDown) / q11EdgeS005G009082E0LogDown)) + ((q11EdgeS005G009082E0LogK : Rat) * L2.hi)) = N3.frac (40350057864929151635376449904413596609525591306126870006534097207901453084227015680348457528307610363667534024327259968636382195539228709771607083847750980001458988183965232321) (46688182126519387459959228247239929498209384044708006749429842772052717402432628844075338903943257687793876856664688075360382304019269931852907662275510272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15562727375506462486653076082413309832736461348236002249809947590684239134144209614691779634647752562597958952221562691786794101339756643950969220758503424000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (950248130965 : Int) * 15562727375506462486653076082413309832736461348236002249809947590684239134144209614691779634647752562597958952221562691786794101339756643950969220758503424000000000000000000000 ≤ (13450019288296990213065279054617885120609930218860846206265010941700005204356854444470243744588574633532860380896716233321844754046934308377941406943278823298013771530504646933 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (13450019288296990213065279054617885120609930218860846206265010941700005204356854444470243744588574633532860380896716233321844754046934308377941406943278823298013771530504646933 : Int) * 1099511627776 < ((950248130965 : Int)+1) * 15562727375506462486653076082413309832736461348236002249809947590684239134144209614691779634647752562597958952221562691786794101339756643950969220758503424000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2))))) + ((q11EdgeS005G009082E0LogK : Rat) * L2.lo))) = N3.frac (950248130965) 1099511627776 := root129_rdn_cert (950248130965 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (46688182126519387459959228247239929498209384044708006749429842772052717402432628844075338903943257687793876856664688075360382304019269931852907662275510272000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((950248130966 : Int)-1) * 46688182126519387459959228247239929498209384044708006749429842772052717402432628844075338903943257687793876856664688075360382304019269931852907662275510272000000000000000000000 < (40350057864929151635376449904413596609525591306126870006534097207901453084227015680348457528307610363667534024327259968636382195539228709771607083847750980001458988183965232321 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (40350057864929151635376449904413596609525591306126870006534097207901453084227015680348457528307610363667534024327259968636382195539228709771607083847750980001458988183965232321 : Int) * 1099511627776 ≤ (950248130966 : Int) * 46688182126519387459959228247239929498209384044708006749429842772052717402432628844075338903943257687793876856664688075360382304019269931852907662275510272000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2))))) + ((q11EdgeS005G009082E0LogUp - q11EdgeS005G009082E0LogDown) / q11EdgeS005G009082E0LogDown)) + ((q11EdgeS005G009082E0LogK : Rat) * L2.hi))) = N3.frac (950248130966) 1099511627776 := root129_rup_cert (950248130966 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G009082E0LogPositive.lo = N3.frac (950248130965) (1099511627776) := by simp only [q11EdgeS005G009082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G009082E0LogPositive.hi = N3.frac (475124065483) (549755813888) := by simp only [q11EdgeS005G009082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (950248130965 : Int) * 1099511627776 = (950248130965 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2))))) + ((q11EdgeS005G009082E0LogK : Rat) * L2.lo))) = q11EdgeS005G009082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (950248130966 : Int) * 549755813888 = (475124065483 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082E0LogY * q11EdgeS005G009082E0LogP6) / ((1 : Rat) - (q11EdgeS005G009082E0LogY ^ 2))))) + ((q11EdgeS005G009082E0LogUp - q11EdgeS005G009082E0LogDown) / q11EdgeS005G009082E0LogDown)) + ((q11EdgeS005G009082E0LogK : Rat) * L2.hi))) = q11EdgeS005G009082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G009082E0LogValue : QI := ⟨((950248130965 : Rat) / 1099511627776), ((475124065483 : Rat) / 549755813888)⟩
theorem q11EdgeS005G009082E0LogValue_exact : logI q11EdgeS005G009082E0LogArgument = q11EdgeS005G009082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082E0LogArgument q11EdgeS005G009082E0LogK q11EdgeS005G009082E0LogPositive q11EdgeS005G009082E0LogValue q11EdgeS005G009082E0LogK_exact q11EdgeS005G009082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E0LogArgument = N3.frac (67506695141453632404719865140980867960321) (28445248654619148752787401572908025000000) := by simp only [q11EdgeS005G009082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (28445248654619148752787401572908025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 28445248654619148752787401572908025000000 < (67506695141453632404719865140980867960321 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082E0LogPositive.lo = N3.frac (950248130965) (1099511627776) := by simp only [q11EdgeS005G009082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082E0LogPositive.hi = N3.frac (475124065483) (549755813888) := by simp only [q11EdgeS005G009082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082E0LogValue.lo = N3.frac (950248130965) (1099511627776) := by simp only [q11EdgeS005G009082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082E0LogValue.hi = N3.frac (475124065483) (549755813888) := by simp only [q11EdgeS005G009082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (950248130965 : Int) * 1099511627776 = (950248130965 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082E0LogPositive.lo = q11EdgeS005G009082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (475124065483 : Int) * 549755813888 = (475124065483 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082E0LogPositive.hi = q11EdgeS005G009082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082E0AtanMagnitude : Rat := ((174402064654156015361 : Rat) / 192589239018750000000)
def q11EdgeS005G009082E0AtanReduced : Rat := ((174402064654156015361 : Rat) / 192589239018750000000)
def q11EdgeS005G009082E0AtanRatio : Rat := ((119840541560374061444 : Rat) / 1293563150037468046083)
def q11EdgeS005G009082E0AtanDown : Rat := ((25465720193 : Rat) / 274877906944)
def q11EdgeS005G009082E0AtanUp : Rat := ((101862880773 : Rat) / 1099511627776)
def q11EdgeS005G009082E0AtanIndex : Nat := 3
theorem q11EdgeS005G009082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082E0AtanArgument = q11EdgeS005G009082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082E0AtanArgument = N3.frac (174402064654156015361) (192589239018750000000) := by simp only [q11EdgeS005G009082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 192589239018750000000 ≤ (174402064654156015361 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G009082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082E0AtanMagnitude = N3.frac (174402064654156015361) (192589239018750000000) := by simp only [q11EdgeS005G009082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (174402064654156015361 : Int) * 192589239018750000000 = (174402064654156015361 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082E0AtanArgument = q11EdgeS005G009082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082E0AtanMagnitude = q11EdgeS005G009082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G009082E0AtanMagnitude = N3.frac (174402064654156015361) (192589239018750000000) := by simp only [q11EdgeS005G009082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (174402064654156015361 : Int) * 1 ≤ (1 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082E0AtanReduced = N3.frac (174402064654156015361) (192589239018750000000) := by simp only [q11EdgeS005G009082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (174402064654156015361 : Int) * 192589239018750000000 = (174402064654156015361 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082E0AtanMagnitude = q11EdgeS005G009082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082E0AtanIndex_exact : atIdx q11EdgeS005G009082E0AtanReduced = q11EdgeS005G009082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G009082E0AtanReduced = N3.frac (174402064654156015361) (192589239018750000000) := by simp only [q11EdgeS005G009082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt12 : (1 : Int) * 192589239018750000000 ≤ (174402064654156015361 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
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
  have hInt24 : (3 : Int) * 192589239018750000000 ≤ (174402064654156015361 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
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
  have hInt36 : (5 : Int) * 192589239018750000000 ≤ (174402064654156015361 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G009082E0AtanIndex]
theorem q11EdgeS005G009082E0AtanRatio_exact : (q11EdgeS005G009082E0AtanReduced - (q11EdgeS005G009082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082E0AtanReduced * ((q11EdgeS005G009082E0AtanIndex : Rat) / 4)) = q11EdgeS005G009082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G009082E0AtanReduced = N3.frac (174402064654156015361) (192589239018750000000) := by simp only [q11EdgeS005G009082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G009082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G009082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G009082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((174402064654156015361 : Int) * 4 - (3 : Int) * 192589239018750000000) * (192589239018750000000 : Int) = (29960135390093515361 : Int) * 192589239018750000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082E0AtanReduced - ((q11EdgeS005G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (29960135390093515361) (192589239018750000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (174402064654156015361 : Int) * (3 : Int) * (256785652025000000000 : Int) = (174402064654156015361 : Int) * 192589239018750000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082E0AtanReduced * ((q11EdgeS005G009082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (174402064654156015361) (256785652025000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 256785652025000000000 + (174402064654156015361 : Int) * 1) * (256785652025000000000 : Int) = (431187716679156015361 : Int) * 1 * 256785652025000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082E0AtanReduced * ((q11EdgeS005G009082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (431187716679156015361) (256785652025000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (192589239018750000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (256785652025000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1293563150037468046083 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (431187716679156015361 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (29960135390093515361 : Int) * 256785652025000000000 * (1293563150037468046083 : Int) = (119840541560374061444 : Int) * 192589239018750000000 * (431187716679156015361 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082E0AtanReduced - ((q11EdgeS005G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082E0AtanReduced * ((q11EdgeS005G009082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (119840541560374061444) (1293563150037468046083) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082E0AtanRatio = N3.frac (119840541560374061444) (1293563150037468046083) := by simp only [q11EdgeS005G009082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (1293563150037468046083 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1293563150037468046083 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (119840541560374061444 : Int) * 1293563150037468046083 = (119840541560374061444 : Int) * 1293563150037468046083 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082E0AtanReduced - ((q11EdgeS005G009082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082E0AtanReduced * ((q11EdgeS005G009082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082E0AtanDown_exact : rdn q11EdgeS005G009082E0AtanRatio = q11EdgeS005G009082E0AtanDown := by
  have hBridge1 : q11EdgeS005G009082E0AtanRatio = N3.frac (119840541560374061444) (1293563150037468046083) := by simp only [q11EdgeS005G009082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1293563150037468046083 : Nat) := by decide +kernel
  have hInt3 : (101862880772 : Int) * 1293563150037468046083 ≤ (119840541560374061444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (119840541560374061444 : Int) * 1099511627776 < ((101862880772 : Int)+1) * 1293563150037468046083 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082E0AtanRatio) = N3.frac (101862880772) 1099511627776 := root129_rdn_cert (101862880772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (101862880772 : Int) * 274877906944 = (25465720193 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082E0AtanRatio) = q11EdgeS005G009082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082E0AtanUp_exact : rup q11EdgeS005G009082E0AtanRatio = q11EdgeS005G009082E0AtanUp := by
  have hBridge1 : q11EdgeS005G009082E0AtanRatio = N3.frac (119840541560374061444) (1293563150037468046083) := by simp only [q11EdgeS005G009082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (1293563150037468046083 : Nat) := by decide +kernel
  have hInt3 : ((101862880773 : Int)-1) * 1293563150037468046083 < (119840541560374061444 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (119840541560374061444 : Int) * 1099511627776 ≤ (101862880773 : Int) * 1293563150037468046083 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082E0AtanRatio) = N3.frac (101862880773) 1099511627776 := root129_rup_cert (101862880773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082E0AtanUp = N3.frac (101862880773) (1099511627776) := by simp only [q11EdgeS005G009082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (101862880773 : Int) * 1099511627776 = (101862880773 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082E0AtanRatio) = q11EdgeS005G009082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082E0AtanH0 : Rat := ((8508709400028127110909612459666134732324106991836590081015611208037506949385248121508314303451976694707533292204728773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS005G009082E0AtanH1 : Rat := ((37451747236958782880784251510358875877613071752429476612521014750658542775623474995285041210683 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS005G009082E0AtanH2 : Rat := ((297111399551741228082856629635163168953757752901811761391207885078336453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS005G009082E0AtanH3 : Rat := ((561443620293596004495277641383304535840089688639 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G009082E0AtanH4 : Rat := ((825299974840524045995255 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G009082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082E0AtanP1 : Rat := ((648502904948167957249 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G009082E0AtanP2 : Rat := ((420556017726212564410471177345741491648001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G009082E0AtanP3 : Rat := ((272731799188882065177714807475646663536524110240011302724309249 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G009082E0AtanP4 : Rat := ((176867364045730416695032111583284095743430006837391946517646459381338745238887296001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G009082E0AtanP5 : Rat := ((114698999374181331299113844152885936993009910550666698698526440994516922217915995569408678871005376661249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G009082E0AtanP6 : Rat := ((74382634288804691905183262849342031135065556419649121720925273925761254579645886103736693759578789804406796330888284186944001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G009082E0AtanH6_exact : hsum (-q11EdgeS005G009082E0AtanDown ^ 2) 6 0 = q11EdgeS005G009082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge8 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (-648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082E0AtanH5_exact : hsum (-q11EdgeS005G009082E0AtanDown ^ 2) 5 1 = q11EdgeS005G009082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge8 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (-648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-648502904948167957249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH6)) = q11EdgeS005G009082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E0AtanDown ^ 2) 5 0 q11EdgeS005G009082E0AtanH6 q11EdgeS005G009082E0AtanH5 q11EdgeS005G009082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_39c745b559085c53 : q11EdgeS005G009082E0AtanH4 = N3.frac (825299974840524045995255) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanH4_exact : hsum (-q11EdgeS005G009082E0AtanDown ^ 2) 4 2 = q11EdgeS005G009082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge8 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (-648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E0AtanH4 = N3.frac (825299974840524045995255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_39c745b559085c53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-648502904948167957249 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-648502904948167957249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH5) = N3.frac (-648502904948167957249) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-648502904948167957249 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825299974840524045995255 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH5)) = N3.frac (825299974840524045995255) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825299974840524045995255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825299974840524045995255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH5)) = q11EdgeS005G009082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E0AtanDown ^ 2) 4 1 q11EdgeS005G009082E0AtanH5 q11EdgeS005G009082E0AtanH4 q11EdgeS005G009082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d8d6391146794bf3 : q11EdgeS005G009082E0AtanH3 = N3.frac (561443620293596004495277641383304535840089688639) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanH3_exact : hsum (-q11EdgeS005G009082E0AtanDown ^ 2) 3 3 = q11EdgeS005G009082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge8 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (-648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E0AtanH3 = N3.frac (561443620293596004495277641383304535840089688639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d8d6391146794bf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E0AtanH4 = N3.frac (825299974840524045995255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_39c745b559085c53
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-648502904948167957249 : Int) * (825299974840524045995255 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-535209431137729771971943216956505452496853495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH4) = N3.frac (-535209431137729771971943216956505452496853495) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-535209431137729771971943216956505452496853495 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561443620293596004495277641383304535840089688639 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH4)) = N3.frac (561443620293596004495277641383304535840089688639) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561443620293596004495277641383304535840089688639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561443620293596004495277641383304535840089688639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH4)) = q11EdgeS005G009082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E0AtanDown ^ 2) 3 2 q11EdgeS005G009082E0AtanH4 q11EdgeS005G009082E0AtanH3 q11EdgeS005G009082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0950f7e7191bee78 : q11EdgeS005G009082E0AtanH2 = N3.frac (297111399551741228082856629635163168953757752901811761391207885078336453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanH2_exact : hsum (-q11EdgeS005G009082E0AtanDown ^ 2) 2 4 = q11EdgeS005G009082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge8 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (-648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E0AtanH2 = N3.frac (297111399551741228082856629635163168953757752901811761391207885078336453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0950f7e7191bee78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E0AtanH3 = N3.frac (561443620293596004495277641383304535840089688639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d8d6391146794bf3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-648502904948167957249 : Int) * (561443620293596004495277641383304535840089688639 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-364097818725013192082246729942099191106180891063621255853789072994111 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH3) = N3.frac (-364097818725013192082246729942099191106180891063621255853789072994111) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-364097818725013192082246729942099191106180891063621255853789072994111 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297111399551741228082856629635163168953757752901811761391207885078336453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH3)) = N3.frac (297111399551741228082856629635163168953757752901811761391207885078336453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297111399551741228082856629635163168953757752901811761391207885078336453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297111399551741228082856629635163168953757752901811761391207885078336453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH3)) = q11EdgeS005G009082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E0AtanDown ^ 2) 2 3 q11EdgeS005G009082E0AtanH3 q11EdgeS005G009082E0AtanH2 q11EdgeS005G009082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d18ab621da5df5e0 : q11EdgeS005G009082E0AtanH1 = N3.frac (37451747236958782880784251510358875877613071752429476612521014750658542775623474995285041210683) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanH1_exact : hsum (-q11EdgeS005G009082E0AtanDown ^ 2) 1 5 = q11EdgeS005G009082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge8 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (-648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E0AtanH1 = N3.frac (37451747236958782880784251510358875877613071752429476612521014750658542775623474995285041210683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d18ab621da5df5e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E0AtanH2 = N3.frac (297111399551741228082856629635163168953757752901811761391207885078336453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0950f7e7191bee78
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-648502904948167957249 : Int) * (297111399551741228082856629635163168953757752901811761391207885078336453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-192677605702519993456624811446432538618064162517025299234860753410423644002987334984142297797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH2) = N3.frac (-192677605702519993456624811446432538618064162517025299234860753410423644002987334984142297797) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-192677605702519993456624811446432538618064162517025299234860753410423644002987334984142297797 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37451747236958782880784251510358875877613071752429476612521014750658542775623474995285041210683 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH2)) = N3.frac (37451747236958782880784251510358875877613071752429476612521014750658542775623474995285041210683) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37451747236958782880784251510358875877613071752429476612521014750658542775623474995285041210683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37451747236958782880784251510358875877613071752429476612521014750658542775623474995285041210683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH2)) = q11EdgeS005G009082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E0AtanDown ^ 2) 1 4 q11EdgeS005G009082E0AtanH2 q11EdgeS005G009082E0AtanH1 q11EdgeS005G009082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_986e5954d50ed9b6 : q11EdgeS005G009082E0AtanH0 = N3.frac (8508709400028127110909612459666134732324106991836590081015611208037506949385248121508314303451976694707533292204728773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanH0_exact : hsum (-q11EdgeS005G009082E0AtanDown ^ 2) 0 6 = q11EdgeS005G009082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge8 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (-648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082E0AtanH0 = N3.frac (8508709400028127110909612459666134732324106991836590081015611208037506949385248121508314303451976694707533292204728773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_986e5954d50ed9b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082E0AtanH1 = N3.frac (37451747236958782880784251510358875877613071752429476612521014750658542775623474995285041210683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d18ab621da5df5e0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-648502904948167957249 : Int) * (37451747236958782880784251510358875877613071752429476612521014750658542775623474995285041210683 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-24287566878552293499567162021216632338474043923583213011941082319457171754616551526087732371537848754652081946091067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH1) = N3.frac (-24287566878552293499567162021216632338474043923583213011941082319457171754616551526087732371537848754652081946091067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-24287566878552293499567162021216632338474043923583213011941082319457171754616551526087732371537848754652081946091067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8508709400028127110909612459666134732324106991836590081015611208037506949385248121508314303451976694707533292204728773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH1)) = N3.frac (8508709400028127110909612459666134732324106991836590081015611208037506949385248121508314303451976694707533292204728773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8508709400028127110909612459666134732324106991836590081015611208037506949385248121508314303451976694707533292204728773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8508709400028127110909612459666134732324106991836590081015611208037506949385248121508314303451976694707533292204728773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082E0AtanDown ^ 2)) * q11EdgeS005G009082E0AtanH1)) = q11EdgeS005G009082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082E0AtanDown ^ 2) 0 5 q11EdgeS005G009082E0AtanH1 q11EdgeS005G009082E0AtanH0 q11EdgeS005G009082E0AtanH1_exact hBridge33
theorem q11EdgeS005G009082E0AtanP0_exact : (q11EdgeS005G009082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G009082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_32c96abd27e18ad3 : q11EdgeS005G009082E0AtanP1 = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanP1_exact : (q11EdgeS005G009082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G009082E0AtanP1 = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_32c96abd27e18ad3
  have hBridge2 : q11EdgeS005G009082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge10 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (648502904948167957249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E0AtanP0 * (q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (648502904948167957249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (648502904948167957249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E0AtanP0 * (q11EdgeS005G009082E0AtanDown ^ 2)) = q11EdgeS005G009082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0AtanDown ^ 2) 0 q11EdgeS005G009082E0AtanP0 q11EdgeS005G009082E0AtanP1 q11EdgeS005G009082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8a6d68a0c4813c6 : q11EdgeS005G009082E0AtanP2 = N3.frac (420556017726212564410471177345741491648001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanP2_exact : (q11EdgeS005G009082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G009082E0AtanP2 = N3.frac (420556017726212564410471177345741491648001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c8a6d68a0c4813c6
  have hBridge2 : q11EdgeS005G009082E0AtanP1 = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_32c96abd27e18ad3
  have hBridge3 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge10 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (648502904948167957249 : Int) * (648502904948167957249 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (420556017726212564410471177345741491648001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E0AtanP1 * (q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (420556017726212564410471177345741491648001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (420556017726212564410471177345741491648001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (420556017726212564410471177345741491648001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E0AtanP1 * (q11EdgeS005G009082E0AtanDown ^ 2)) = q11EdgeS005G009082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0AtanDown ^ 2) 1 q11EdgeS005G009082E0AtanP1 q11EdgeS005G009082E0AtanP2 q11EdgeS005G009082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9c784bff0a8ffec4 : q11EdgeS005G009082E0AtanP3 = N3.frac (272731799188882065177714807475646663536524110240011302724309249) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanP3_exact : (q11EdgeS005G009082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G009082E0AtanP3 = N3.frac (272731799188882065177714807475646663536524110240011302724309249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9c784bff0a8ffec4
  have hBridge2 : q11EdgeS005G009082E0AtanP2 = N3.frac (420556017726212564410471177345741491648001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c8a6d68a0c4813c6
  have hBridge3 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge10 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (420556017726212564410471177345741491648001 : Int) * (648502904948167957249 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (272731799188882065177714807475646663536524110240011302724309249 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E0AtanP2 * (q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (272731799188882065177714807475646663536524110240011302724309249) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272731799188882065177714807475646663536524110240011302724309249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (272731799188882065177714807475646663536524110240011302724309249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E0AtanP2 * (q11EdgeS005G009082E0AtanDown ^ 2)) = q11EdgeS005G009082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0AtanDown ^ 2) 2 q11EdgeS005G009082E0AtanP2 q11EdgeS005G009082E0AtanP3 q11EdgeS005G009082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bf6a1ddd0e7cebd5 : q11EdgeS005G009082E0AtanP4 = N3.frac (176867364045730416695032111583284095743430006837391946517646459381338745238887296001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanP4_exact : (q11EdgeS005G009082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G009082E0AtanP4 = N3.frac (176867364045730416695032111583284095743430006837391946517646459381338745238887296001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bf6a1ddd0e7cebd5
  have hBridge2 : q11EdgeS005G009082E0AtanP3 = N3.frac (272731799188882065177714807475646663536524110240011302724309249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9c784bff0a8ffec4
  have hBridge3 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge10 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272731799188882065177714807475646663536524110240011302724309249 : Int) * (648502904948167957249 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (176867364045730416695032111583284095743430006837391946517646459381338745238887296001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E0AtanP3 * (q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (176867364045730416695032111583284095743430006837391946517646459381338745238887296001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176867364045730416695032111583284095743430006837391946517646459381338745238887296001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (176867364045730416695032111583284095743430006837391946517646459381338745238887296001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E0AtanP3 * (q11EdgeS005G009082E0AtanDown ^ 2)) = q11EdgeS005G009082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0AtanDown ^ 2) 3 q11EdgeS005G009082E0AtanP3 q11EdgeS005G009082E0AtanP4 q11EdgeS005G009082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bfc289972faa4902 : q11EdgeS005G009082E0AtanP5 = N3.frac (114698999374181331299113844152885936993009910550666698698526440994516922217915995569408678871005376661249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanP5_exact : (q11EdgeS005G009082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G009082E0AtanP5 = N3.frac (114698999374181331299113844152885936993009910550666698698526440994516922217915995569408678871005376661249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bfc289972faa4902
  have hBridge2 : q11EdgeS005G009082E0AtanP4 = N3.frac (176867364045730416695032111583284095743430006837391946517646459381338745238887296001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bf6a1ddd0e7cebd5
  have hBridge3 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge10 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176867364045730416695032111583284095743430006837391946517646459381338745238887296001 : Int) * (648502904948167957249 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (114698999374181331299113844152885936993009910550666698698526440994516922217915995569408678871005376661249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E0AtanP4 * (q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (114698999374181331299113844152885936993009910550666698698526440994516922217915995569408678871005376661249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114698999374181331299113844152885936993009910550666698698526440994516922217915995569408678871005376661249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (114698999374181331299113844152885936993009910550666698698526440994516922217915995569408678871005376661249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E0AtanP4 * (q11EdgeS005G009082E0AtanDown ^ 2)) = q11EdgeS005G009082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0AtanDown ^ 2) 4 q11EdgeS005G009082E0AtanP4 q11EdgeS005G009082E0AtanP5 q11EdgeS005G009082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4f65fcb6a67b2891 : q11EdgeS005G009082E0AtanP6 = N3.frac (74382634288804691905183262849342031135065556419649121720925273925761254579645886103736693759578789804406796330888284186944001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanP6_exact : (q11EdgeS005G009082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G009082E0AtanP6 = N3.frac (74382634288804691905183262849342031135065556419649121720925273925761254579645886103736693759578789804406796330888284186944001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4f65fcb6a67b2891
  have hBridge2 : q11EdgeS005G009082E0AtanP5 = N3.frac (114698999374181331299113844152885936993009910550666698698526440994516922217915995569408678871005376661249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_bfc289972faa4902
  have hBridge3 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25465720193 : Int) * (25465720193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (648502904948167957249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082E0AtanDown ^ 2) = (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanDown) := pow_two q11EdgeS005G009082E0AtanDown
  have hBridge10 : (q11EdgeS005G009082E0AtanDown ^ 2) = N3.frac (648502904948167957249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114698999374181331299113844152885936993009910550666698698526440994516922217915995569408678871005376661249 : Int) * (648502904948167957249 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (74382634288804691905183262849342031135065556419649121720925273925761254579645886103736693759578789804406796330888284186944001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082E0AtanP5 * (q11EdgeS005G009082E0AtanDown ^ 2)) = N3.frac (74382634288804691905183262849342031135065556419649121720925273925761254579645886103736693759578789804406796330888284186944001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74382634288804691905183262849342031135065556419649121720925273925761254579645886103736693759578789804406796330888284186944001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (74382634288804691905183262849342031135065556419649121720925273925761254579645886103736693759578789804406796330888284186944001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082E0AtanP5 * (q11EdgeS005G009082E0AtanDown ^ 2)) = q11EdgeS005G009082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082E0AtanDown ^ 2) 5 q11EdgeS005G009082E0AtanP5 q11EdgeS005G009082E0AtanP6 q11EdgeS005G009082E0AtanP5_exact hBridge19
def q11EdgeS005G009082E0AtanSeries : QI := ⟨((212834818316355188115499262799188559642968089323342367164380447470664457835949788130305392823341875938409197940757887352617043155791209048203454074652407 : Rat) / (45045 * 2 ^ 494)), ((212834818318463703793946059440322221237824949079767539094676630811476174443259536852533811529182476842603039201977345742694125679643786096808810265639177 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS005G009082E0AtanShifted : QI := ⟨((161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G009082E0AtanPositive : QI := ⟨((161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS005G009082E0AtanValue : QI := ⟨((404554949447 : Rat) / 549755813888), ((50569368681 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_4bf88af45f27d214 : q11EdgeS005G009082E0AtanSeries.lo = N3.frac (212834818316355188115499262799188559642968089323342367164380447470664457835949788130305392823341875938409197940757887352617043155791209048203454074652407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_270914b8ed795829 : q11EdgeS005G009082E0AtanSeries.hi = N3.frac (212834818318463703793946059440322221237824949079767539094676630811476174443259536852533811529182476842603039201977345742694125679643786096808810265639177) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanSeries_exact : atser q11EdgeS005G009082E0AtanRatio = q11EdgeS005G009082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082E0AtanRatio q11EdgeS005G009082E0AtanDown q11EdgeS005G009082E0AtanUp q11EdgeS005G009082E0AtanH0 q11EdgeS005G009082E0AtanP6 q11EdgeS005G009082E0AtanSeries
    q11EdgeS005G009082E0AtanDown_exact q11EdgeS005G009082E0AtanUp_exact q11EdgeS005G009082E0AtanH0_exact q11EdgeS005G009082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E0AtanDown = N3.frac (25465720193) (274877906944) := by simp only [q11EdgeS005G009082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082E0AtanUp = N3.frac (101862880773) (1099511627776) := by simp only [q11EdgeS005G009082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082E0AtanH0 = N3.frac (8508709400028127110909612459666134732324106991836590081015611208037506949385248121508314303451976694707533292204728773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_986e5954d50ed9b6
  have hBridge7 : q11EdgeS005G009082E0AtanP6 = N3.frac (74382634288804691905183262849342031135065556419649121720925273925761254579645886103736693759578789804406796330888284186944001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4f65fcb6a67b2891
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (25465720193 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G009082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25465720193 : Int) * (8508709400028127110909612459666134732324106991836590081015611208037506949385248121508314303451976694707533292204728773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (216680412784665191336261668611924285291204661242705538182382756288757864622337742024209597174807732520179026788517731004674213189 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanH0) = N3.frac (216680412784665191336261668611924285291204661242705538182382756288757864622337742024209597174807732520179026788517731004674213189) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25465720193 : Int) * (74382634288804691905183262849342031135065556419649121720925273925761254579645886103736693759578789804406796330888284186944001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1894207352016947836482969058108116079039873650494639420983281658855314763645901968541305615028362674696584673709940088246582433225912193 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanP6) = N3.frac (1894207352016947836482969058108116079039873650494639420983281658855314763645901968541305615028362674696584673709940088246582433225912193) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1894207352016947836482969058108116079039873650494639420983281658855314763645901968541305615028362674696584673709940088246582433225912193 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1894207352016947836482969058108116079039873650494639420983281658855314763645901968541305615028362674696584673709940088246582433225912193 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanP6) / (13 : Rat)) = N3.frac (1894207352016947836482969058108116079039873650494639420983281658855314763645901968541305615028362674696584673709940088246582433225912193) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((216680412784665191336261668611924285291204661242705538182382756288757864622337742024209597174807732520179026788517731004674213189 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1894207352016947836482969058108116079039873650494639420983281658855314763645901968541305615028362674696584673709940088246582433225912193 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (212834818316355188115499262799188559642968089323342367164380447470664457835949788130305392823341875938409197940757887352617043155791209048203454074652407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanH0) - ((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanP6) / (13 : Rat))) = N3.frac (212834818316355188115499262799188559642968089323342367164380447470664457835949788130305392823341875938409197940757887352617043155791209048203454074652407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((216680412784665191336261668611924285291204661242705538182382756288757864622337742024209597174807732520179026788517731004674213189 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1894207352016947836482969058108116079039873650494639420983281658855314763645901968541305615028362674696584673709940088246582433225912193 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (212834818316368314972448740247695386618540778567770113488778375321851871977845655461617458923983867186321344494093534684405853040602757864465709646149897 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanH0) + ((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanP6) / (13 : Rat))) = N3.frac (212834818316368314972448740247695386618540778567770113488778375321851871977845655461617458923983867186321344494093534684405853040602757864465709646149897) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((101862880773 : Int) * 274877906944 - (25465720193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G009082E0AtanUp - q11EdgeS005G009082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((212834818316368314972448740247695386618540778567770113488778375321851871977845655461617458923983867186321344494093534684405853040602757864465709646149897 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (212834818318463703793946059440322221237824949079767539094676630811476174443259536852533811529182476842603039201977345742694125679643786096808810265639177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanH0) + ((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G009082E0AtanUp - q11EdgeS005G009082E0AtanDown)) = N3.frac (212834818318463703793946059440322221237824949079767539094676630811476174443259536852533811529182476842603039201977345742694125679643786096808810265639177) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G009082E0AtanSeries.lo = N3.frac (212834818316355188115499262799188559642968089323342367164380447470664457835949788130305392823341875938409197940757887352617043155791209048203454074652407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4bf88af45f27d214
  have hBridge52 : q11EdgeS005G009082E0AtanSeries.hi = N3.frac (212834818318463703793946059440322221237824949079767539094676630811476174443259536852533811529182476842603039201977345742694125679643786096808810265639177) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_270914b8ed795829
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (212834818316355188115499262799188559642968089323342367164380447470664457835949788130305392823341875938409197940757887352617043155791209048203454074652407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (212834818316355188115499262799188559642968089323342367164380447470664457835949788130305392823341875938409197940757887352617043155791209048203454074652407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanH0) - ((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanP6) / (13 : Rat))) = q11EdgeS005G009082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (212834818318463703793946059440322221237824949079767539094676630811476174443259536852533811529182476842603039201977345742694125679643786096808810265639177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (212834818318463703793946059440322221237824949079767539094676630811476174443259536852533811529182476842603039201977345742694125679643786096808810265639177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanH0) + ((q11EdgeS005G009082E0AtanDown * q11EdgeS005G009082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G009082E0AtanUp - q11EdgeS005G009082E0AtanDown)) = q11EdgeS005G009082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9bc46f8aba9927dd : q11EdgeS005G009082E0AtanShifted.lo = N3.frac (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc3c3f08e3221594 : q11EdgeS005G009082E0AtanShifted.hi = N3.frac (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanShifted_exact : atanS q11EdgeS005G009082E0AtanReduced = q11EdgeS005G009082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082E0AtanReduced q11EdgeS005G009082E0AtanRatio q11EdgeS005G009082E0AtanIndex q11EdgeS005G009082E0AtanSeries q11EdgeS005G009082E0AtanShifted
    q11EdgeS005G009082E0AtanIndex_exact q11EdgeS005G009082E0AtanRatio_exact q11EdgeS005G009082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082E0AtanSeries.lo = N3.frac (212834818316355188115499262799188559642968089323342367164380447470664457835949788130305392823341875938409197940757887352617043155791209048203454074652407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4bf88af45f27d214
  have hBridge9 : q11EdgeS005G009082E0AtanSeries.hi = N3.frac (212834818318463703793946059440322221237824949079767539094676630811476174443259536852533811529182476842603039201977345742694125679643786096808810265639177) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_270914b8ed795829
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (212834818316355188115499262799188559642968089323342367164380447470664457835949788130305392823341875938409197940757887352617043155791209048203454074652407 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G009082E0AtanSeries.lo) = N3.frac (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (212834818318463703793946059440322221237824949079767539094676630811476174443259536852533811529182476842603039201977345742694125679643786096808810265639177 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G009082E0AtanSeries.hi) = N3.frac (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G009082E0AtanShifted.lo = N3.frac (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9bc46f8aba9927dd
  have hBridge21 : q11EdgeS005G009082E0AtanShifted.hi = N3.frac (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc3c3f08e3221594
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G009082E0AtanSeries.lo) = q11EdgeS005G009082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G009082E0AtanSeries.hi) = q11EdgeS005G009082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G009082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7da32ed0549d70a1 : q11EdgeS005G009082E0AtanPositive.lo = N3.frac (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2bed3e6d2cd034e9 : q11EdgeS005G009082E0AtanPositive.hi = N3.frac (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G009082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082E0AtanPositive_exact : atanP q11EdgeS005G009082E0AtanMagnitude = q11EdgeS005G009082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082E0AtanMagnitude q11EdgeS005G009082E0AtanReduced q11EdgeS005G009082E0AtanShifted q11EdgeS005G009082E0AtanPositive
    q11EdgeS005G009082E0AtanReduced_exact q11EdgeS005G009082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E0AtanMagnitude = N3.frac (174402064654156015361) (192589239018750000000) := by simp only [q11EdgeS005G009082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (174402064654156015361 : Int) * 1 ≤ (1 : Int) * 192589239018750000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082E0AtanShifted.lo = N3.frac (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9bc46f8aba9927dd
  have hBridge10 : q11EdgeS005G009082E0AtanShifted.hi = N3.frac (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc3c3f08e3221594
  have hBridge11 : q11EdgeS005G009082E0AtanPositive.lo = N3.frac (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7da32ed0549d70a1
  have hBridge12 : q11EdgeS005G009082E0AtanPositive.hi = N3.frac (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bed3e6d2cd034e9
  have hInt13 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082E0AtanShifted.lo = q11EdgeS005G009082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082E0AtanShifted.hi = q11EdgeS005G009082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082E0AtanValue_exact : atanI q11EdgeS005G009082E0AtanArgument = q11EdgeS005G009082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082E0AtanArgument q11EdgeS005G009082E0AtanMagnitude q11EdgeS005G009082E0AtanPositive q11EdgeS005G009082E0AtanValue
    q11EdgeS005G009082E0AtanMagnitude_exact q11EdgeS005G009082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E0AtanArgument = N3.frac (174402064654156015361) (192589239018750000000) := by simp only [q11EdgeS005G009082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (192589239018750000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 192589239018750000000 ≤ (174402064654156015361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G009082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082E0AtanPositive.lo = N3.frac (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7da32ed0549d70a1
  have hBridge10 : q11EdgeS005G009082E0AtanPositive.hi = N3.frac (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2bed3e6d2cd034e9
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (809109898894 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39298736794830540034032102544540608534841313387086239531258828148059265847530438428675423114942040451738341479244919171197642495883340782064736422287047090407898873856 rfl
  have hInt13 : (161685928106850483665259195392087158823675495876025988674183114795600452056127977854127703291181198213025403344679110208314898535352305166592963973794665431755026517831 : Int) * 1099511627776 < ((809109898894 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 180418706094206756938755471230511229343979941825950675297570430049323343488620096506198308779581390549659164946323457904310879479856566736094390105712952909592101126143 rfl
  have hBridge14 : (rdn q11EdgeS005G009082E0AtanPositive.lo) = N3.frac (809109898894) 1099511627776 := root129_rdn_cert (809109898894 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((809109898896 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40675187751677949820287277358476210669021101897197612335361969153142494220297285077218254020030909987157581097142224569617209316267368056425597143581888578199522115583 rfl
  have hInt17 : (161685928107051567390306373757325521452799396936703770684247469892977692291203479620777350562863292285118655797927112871158058825195821031366584620307565259011955175609 : Int) * 1099511627776 ≤ (809109898896 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179042255137359347152500296416575627209800153315839302493467289044240115115853249857655477874492521014239925328426152505891312659472539461733529384418111421800477884416 rfl
  have hBridge18 : (rup q11EdgeS005G009082E0AtanPositive.hi) = N3.frac (809109898896) 1099511627776 := root129_rup_cert (809109898896 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G009082E0AtanValue.lo = N3.frac (404554949447) (549755813888) := by simp only [q11EdgeS005G009082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G009082E0AtanValue.hi = N3.frac (50569368681) (68719476736) := by simp only [q11EdgeS005G009082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (809109898894 : Int) * 549755813888 = (404554949447 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G009082E0AtanPositive.lo) = q11EdgeS005G009082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (809109898896 : Int) * 68719476736 = (50569368681 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G009082E0AtanPositive.hi) = q11EdgeS005G009082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G009082E0 : EV := ⟨⟨((69566229205 : Rat) / 274877906944), ((34783114603 : Rat) / 137438953472)⟩, ⟨((950248130965 : Rat) / 2199023255552), ((475124065483 : Rat) / 1099511627776)⟩, ⟨((404554949447 : Rat) / 549755813888), ((50569368681 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G009082E0AtU_exact : edge q11EdgeS005G009082E0U q11EdgeS005G009082Y = q11EdgeS005G009082E0 := by
  refine q11Edge082_exact q11EdgeS005G009082E0U q11EdgeS005G009082Y q11EdgeS005G009082E0LogArgument q11EdgeS005G009082E0AtanArgument q11EdgeS005G009082E0LogValue q11EdgeS005G009082E0AtanValue q11EdgeS005G009082E0
    q11EdgeS005G009082E0LogArgument_exact q11EdgeS005G009082E0AtanArgument_exact q11EdgeS005G009082E0LogValue_exact q11EdgeS005G009082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082E0U = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (168657192715339445000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 168657192715339445000 ≤ (174402064654156015361 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G009082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082E0LogValue.lo = N3.frac (950248130965) (1099511627776) := by simp only [q11EdgeS005G009082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082E0LogValue.hi = N3.frac (475124065483) (549755813888) := by simp only [q11EdgeS005G009082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (950248130965 : Int) * (2199023255552 : Int) = (950248130965 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.lo) = N3.frac (950248130965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (475124065483 : Int) * (1099511627776 : Int) = (475124065483 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.hi) = N3.frac (475124065483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082E0AtanValue.lo = N3.frac (404554949447) (549755813888) := by simp only [q11EdgeS005G009082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082E0AtanValue.hi = N3.frac (50569368681) (68719476736) := by simp only [q11EdgeS005G009082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((950248130965 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1248775124587 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1248775124587) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (174402064654156015361 : Int) * (-1248775124587 : Int) * (370881088997146805152660848640000 : Int) = (-217788960016723707149768260780907 : Int) * 168657192715339445000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.lo) - (1 : Rat))) = N3.frac (-217788960016723707149768260780907) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (404554949447 : Int) * (1159003403116083766102065152 : Int) = (973911623190832576689140625 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082E0AtanValue.lo) = N3.frac (973911623190832576689140625) (1159003403116083766102065152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (370881088997146805152660848640000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-217788960016723707149768260780907 : Int) * 1159003403116083766102065152 + (973911623190832576689140625 : Int) * 370881088997146805152660848640000) * (370881088997146805152660848640000 : Int) = (93862759404342717390756739219093 : Int) * 370881088997146805152660848640000 * 1159003403116083766102065152 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E0AtanValue.lo)) = N3.frac (93862759404342717390756739219093) (370881088997146805152660848640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((475124065483 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-624387562293 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.hi) - (1 : Rat)) = N3.frac (-624387562293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (174402064654156015361 : Int) * (-624387562293 : Int) * (185440544498573402576330424320000 : Int) = (-108894480008274652542557052382773 : Int) * 168657192715339445000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.hi) - (1 : Rat))) = N3.frac (-108894480008274652542557052382773) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11144263491500805443289088 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (50569368681 : Int) * (11144263491500805443289088 : Int) = (9364534838396537905546875 : Int) * 33731438543067889 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082E0AtanValue.hi) = N3.frac (9364534838396537905546875) (11144263491500805443289088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (11144263491500805443289088 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (185440544498573402576330424320000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-108894480008274652542557052382773 : Int) * 11144263491500805443289088 + (9364534838396537905546875 : Int) * 185440544498573402576330424320000) * (185440544498573402576330424320000 : Int) = (46931379702643738205742947617227 : Int) * 185440544498573402576330424320000 * 11144263491500805443289088 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E0AtanValue.hi)) = N3.frac (46931379702643738205742947617227) (185440544498573402576330424320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (370881088997146805152660848640000 : Nat) := by decide +kernel
  have hInt79 : (278264916820 : Int) * 370881088997146805152660848640000 ≤ (93862759404342717390756739219093 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (93862759404342717390756739219093 : Int) * 1099511627776 < ((278264916820 : Int)+1) * 370881088997146805152660848640000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E0AtanValue.lo))) = N3.frac (278264916820) 1099511627776 := root129_rdn_cert (278264916820 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (185440544498573402576330424320000 : Nat) := by decide +kernel
  have hInt83 : ((278264916824 : Int)-1) * 185440544498573402576330424320000 < (46931379702643738205742947617227 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (46931379702643738205742947617227 : Int) * 1099511627776 ≤ (278264916824 : Int) * 185440544498573402576330424320000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E0AtanValue.hi))) = N3.frac (278264916824) 1099511627776 := root129_rup_cert (278264916824 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082E0.g.lo = N3.frac (69566229205) (274877906944) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (278264916820 : Int) * 274877906944 = (69566229205 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E0AtanValue.lo))) = q11EdgeS005G009082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082E0.g.hi = N3.frac (34783114603) (137438953472) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (278264916824 : Int) * 137438953472 = (34783114603 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082E0AtanValue.hi))) = q11EdgeS005G009082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082E0.l.lo = N3.frac (950248130965) (2199023255552) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (950248130965 : Int) * 2199023255552 = (950248130965 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.lo) = q11EdgeS005G009082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082E0.l.hi = N3.frac (475124065483) (1099511627776) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (475124065483 : Int) * 1099511627776 = (475124065483 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082E0LogValue.hi) = q11EdgeS005G009082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082E0.a.lo = N3.frac (404554949447) (549755813888) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (404554949447 : Int) * 549755813888 = (404554949447 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082E0AtanValue.lo = q11EdgeS005G009082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082E0.a.hi = N3.frac (50569368681) (68719476736) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (50569368681 : Int) * 68719476736 = (50569368681 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082E0AtanValue.hi = q11EdgeS005G009082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082E0_exact : edge (q11EdgeS005G009082X) q11EdgeS005G009082Y = q11EdgeS005G009082E0 := by
  rw [q11EdgeS005G009082E0U_exact]
  exact q11EdgeS005G009082E0AtU_exact

end Li2Lean.P0.Q11Data
end
